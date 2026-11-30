// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Kol-3 (KONU-4-ONCU-ARGE-VITRIN) — Sun-Zhang-Ni Bounded-Treewidth Min-Fill Bag DP
// + k>=4 Coupled Tuple Common-Subtree Sharing DAG Extractor (v6.9.0) for:
//   egraphs-good/extraction-gym: src/extract/tw4_dp_coupled_dag.rs
//
// Grounded in:
//   - Sun, Zhang & Ni (2024), "E-Graphs as Circuits, and Optimal Extraction via Treewidth",
//     https://arxiv.org/abs/2408.17042
//   - egraphs-good/extraction-gym, https://github.com/egraphs-good/extraction-gym

use super::*;
use crate::extract::faster_bottom_up::FasterBottomUpExtractor;
use crate::extract::faster_greedy_dag::FasterGreedyDagExtractor;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

const DEFAULT_MAX_ROUNDS: usize = 6;
const DEFAULT_MAX_CONE_HOPS: usize = 4;
const DEFAULT_MAX_PAIRWISE_FANIN: usize = 12;
const DEFAULT_MAX_CANDS_PER_HUB_CONSUMER: usize = 2;
const TW_EXACT_CLASS_CAP: usize = 40;
const TW_EXACT_WIDTH_CAP: usize = 6;
const TW_EXACT_CAND_CAP: usize = 6;
const TW_EXACT_STATE_CAP: usize = 24_000;
const MAX_BNB_NODES: usize = 60_000;
const MAX_K_WINDOWS: usize = 24;
const MAX_K_TUPLE: usize = 6;
const UNBOUNDED_PENALTY: f64 = 1.0e30;
const INVALID_U32: u32 = u32::MAX;

#[derive(Debug, Clone, Default)]
pub struct Tw4DpDiagnostics {
    pub raw_classes: usize,
    pub raw_nodes: usize,
    pub raw_treewidth: usize,
    pub raw_max_bag: usize,
    pub simp_classes: usize,
    pub simp_nodes: usize,
    pub simp_treewidth: usize,
    pub simp_max_bag: usize,
    pub exact_bag_dp_used: bool,
    pub exact_hub_bnb_used: bool,
    pub k_tuple_improvements: usize,
}

pub struct Tw4DpCoupledDagExtractor;

struct CsrConeGraph {
    num_classes: usize,
    roots: Vec<u32>,
    class_ids: Vec<ClassId>,
    class_node_offsets: Vec<u32>,
    node_ids: Vec<NodeId>,
    node_cost: Vec<f64>,
    child_offsets: Vec<u32>,
    child_cids: Vec<u32>,
    raw_child_offsets: Vec<u32>,
    raw_child_cids: Vec<u32>,
    min_class_cost: Vec<f64>,
    all_nonneg: bool,
}

impl CsrConeGraph {
    #[inline]
    fn class_nodes(&self, c: u32) -> std::ops::Range<u32> {
        let ci = c as usize;
        self.class_node_offsets[ci]..self.class_node_offsets[ci + 1]
    }

    #[inline]
    fn children(&self, nid: u32) -> &[u32] {
        let ni = nid as usize;
        let s = self.child_offsets[ni] as usize;
        let e = self.child_offsets[ni + 1] as usize;
        &self.child_cids[s..e]
    }

    #[inline]
    fn raw_children(&self, nid: u32) -> &[u32] {
        let ni = nid as usize;
        let s = self.raw_child_offsets[ni] as usize;
        let e = self.raw_child_offsets[ni + 1] as usize;
        &self.raw_child_cids[s..e]
    }
}

struct CsrEvalScratch {
    color: Vec<u8>,
    touched: Vec<u32>,
    postorder: Vec<u32>,
    stack: Vec<(u32, u32)>,
    tree_memo: Vec<f64>,
    in_base_epoch: Vec<u32>,
    can_reach_c_epoch: Vec<u32>,
    base_postorder: Vec<u32>,
    delta_color: Vec<u8>,
    delta_touched: Vec<u32>,
    extra_roots: Vec<u32>,
    epoch: u32,
}

impl CsrEvalScratch {
    fn new(num_classes: usize) -> Self {
        Self {
            color: vec![0; num_classes],
            touched: Vec::with_capacity(num_classes),
            postorder: Vec::with_capacity(num_classes),
            stack: Vec::with_capacity(num_classes * 2),
            tree_memo: vec![0.0; num_classes],
            in_base_epoch: vec![0; num_classes],
            can_reach_c_epoch: vec![0; num_classes],
            base_postorder: Vec::with_capacity(num_classes),
            delta_color: vec![0; num_classes],
            delta_touched: Vec::with_capacity(64),
            extra_roots: Vec::with_capacity(16),
            epoch: 0,
        }
    }

    #[inline]
    fn clear_full_colors(&mut self) {
        for c in self.touched.drain(..) {
            self.color[c as usize] = 0;
        }
    }

    #[inline]
    fn clear_delta_colors(&mut self) {
        for c in self.delta_touched.drain(..) {
            self.delta_color[c as usize] = 0;
        }
    }
}

#[derive(Clone)]
enum NiceBagKind {
    Leaf,
    Introduce { child: usize, vertex: u32 },
    Forget { child: usize, vertex: u32 },
    Join { left: usize, right: usize },
}

#[derive(Clone)]
struct NiceBagNode {
    bag: Vec<u32>,
    kind: NiceBagKind,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct BagSummaryKey {
    choices: Vec<u8>,
    reach_bits: u64,
}

#[derive(Clone)]
struct BagDpEntry {
    cost: f64,
    assigned: Vec<(u32, u32)>,
}

impl Tw4DpCoupledDagExtractor {
    fn reachable_cone_from_roots(egraph: &EGraph, roots: &[ClassId]) -> FxHashSet<ClassId> {
        let mut visited: FxHashSet<ClassId> = FxHashSet::default();
        let mut queue: VecDeque<ClassId> = VecDeque::new();
        for rt in roots {
            if egraph.classes().contains_key(rt) && visited.insert(rt.clone()) {
                queue.push_back(rt.clone());
            }
        }
        while let Some(cid) = queue.pop_front() {
            if let Some(cls) = egraph.classes().get(&cid) {
                for nid in &cls.nodes {
                    for ch in &egraph[nid].children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if egraph.classes().contains_key(ch_cid) && visited.insert(ch_cid.clone()) {
                            queue.push_back(ch_cid.clone());
                        }
                    }
                }
            }
        }
        visited
    }

    pub fn min_fill_decomposition_from_adj(
        adj_in: &FxHashMap<u32, FxHashSet<u32>>,
    ) -> (usize, usize, Vec<(u32, Vec<u32>)>) {
        if adj_in.is_empty() {
            return (0, 0, Vec::new());
        }
        let mut g: FxHashMap<u32, FxHashSet<u32>> = FxHashMap::default();
        for (&u, ns) in adj_in {
            let clean: FxHashSet<u32> = ns.iter().copied().filter(|&x| x != u).collect();
            g.insert(u, clean);
        }
        for (&u, ns) in adj_in {
            for &v in ns {
                if u != v {
                    g.entry(v).or_default().insert(u);
                }
            }
        }

        let mut max_bag: usize = 1;
        let mut steps: Vec<(u32, Vec<u32>)> = Vec::with_capacity(g.len());

        while !g.is_empty() {
            let mut peeled = true;
            while peeled && !g.is_empty() {
                peeled = false;
                let mut keys: Vec<u32> = g.keys().copied().collect();
                keys.sort_unstable();
                for u in keys {
                    let deg = match g.get(&u) {
                        Some(s) => s.len(),
                        None => continue,
                    };
                    if deg <= 1 {
                        let nbrs: Vec<u32> = g.remove(&u).unwrap().into_iter().collect();
                        let mut bag = Vec::with_capacity(nbrs.len() + 1);
                        bag.push(u);
                        for &w in &nbrs {
                            if let Some(ws) = g.get_mut(&w) {
                                ws.remove(&u);
                            }
                            bag.push(w);
                        }
                        bag.sort_unstable();
                        if bag.len() > max_bag {
                            max_bag = bag.len();
                        }
                        steps.push((u, bag));
                        peeled = true;
                    } else if deg == 2 {
                        let nbrs: Vec<u32> = g.remove(&u).unwrap().into_iter().collect();
                        let w1 = nbrs[0];
                        let w2 = nbrs[1];
                        if let Some(s1) = g.get_mut(&w1) {
                            s1.remove(&u);
                            s1.insert(w2);
                        }
                        if let Some(s2) = g.get_mut(&w2) {
                            s2.remove(&u);
                            s2.insert(w1);
                        }
                        let mut bag = vec![u, w1, w2];
                        bag.sort_unstable();
                        if 3 > max_bag {
                            max_bag = 3;
                        }
                        steps.push((u, bag));
                        peeled = true;
                    }
                }
            }
            if g.is_empty() {
                break;
            }

            let mut by_deg: Vec<(usize, u32)> = g.iter().map(|(&u, ns)| (ns.len(), u)).collect();
            by_deg.sort_unstable();
            let probe_len = by_deg.len().min(64);
            let mut best_u = by_deg[0].1;
            let mut best_key = (usize::MAX, usize::MAX, u32::MAX);

            for &(d, u) in &by_deg[..probe_len] {
                let key = if d <= 32 {
                    let ns: Vec<u32> = g[&u].iter().copied().collect();
                    let mut fill = 0usize;
                    for i in 0..ns.len() {
                        let ni = &g[&ns[i]];
                        for j in (i + 1)..ns.len() {
                            if !ni.contains(&ns[j]) {
                                fill += 1;
                            }
                        }
                    }
                    (fill, d, u)
                } else {
                    (d * d, d, u)
                };
                if key < best_key {
                    best_key = key;
                    best_u = u;
                }
            }

            let nbrs: Vec<u32> = g.remove(&best_u).unwrap().into_iter().collect();
            let mut bag = Vec::with_capacity(nbrs.len() + 1);
            bag.push(best_u);
            bag.extend_from_slice(&nbrs);
            bag.sort_unstable();
            if bag.len() > max_bag {
                max_bag = bag.len();
            }
            for i in 0..nbrs.len() {
                let u1 = nbrs[i];
                if let Some(s1) = g.get_mut(&u1) {
                    s1.remove(&best_u);
                    for &u2 in &nbrs[(i + 1)..] {
                        s1.insert(u2);
                    }
                }
                for &u2 in &nbrs[(i + 1)..] {
                    if let Some(s2) = g.get_mut(&u2) {
                        s2.insert(u1);
                    }
                }
            }
            steps.push((best_u, bag));
        }

        (max_bag.saturating_sub(1), max_bag, steps)
    }

    fn sun_zhang_simplify_adj(
        csr: &CsrConeGraph,
        ub_cost: f64,
    ) -> (FxHashMap<u32, FxHashSet<u32>>, usize) {
        let mut cands: FxHashMap<u32, Vec<(u32, f64, FxHashSet<u32>)>> = FxHashMap::default();
        for c in 0..(csr.num_classes as u32) {
            let mut lst = Vec::new();
            for nid in csr.class_nodes(c) {
                let w = csr.node_cost[nid as usize];
                if csr.all_nonneg && w > ub_cost + EPSILON_ALLOWANCE {
                    continue;
                }
                let chs: FxHashSet<u32> = csr
                    .children(nid)
                    .iter()
                    .copied()
                    .filter(|&x| x != c)
                    .collect();
                lst.push((nid, w, chs));
            }
            cands.insert(c, lst);
        }

        let mut roots: FxHashSet<u32> = csr.roots.iter().copied().collect();
        let mut fixed_offset = 0.0_f64;

        for _ in 0..64 {
            let mut changed = false;

            loop {
                let zero_leaves: FxHashSet<u32> = cands
                    .iter()
                    .filter(|(_, lst)| {
                        lst.len() == 1 && lst[0].1.abs() == 0.0 && lst[0].2.is_empty()
                    })
                    .map(|(&c, _)| c)
                    .collect();
                if zero_leaves.is_empty() {
                    break;
                }
                for &z in &zero_leaves {
                    cands.remove(&z);
                    roots.remove(&z);
                }
                for lst in cands.values_mut() {
                    for it in lst.iter_mut() {
                        it.2.retain(|x| !zero_leaves.contains(x));
                    }
                }
                changed = true;
            }

            let keys: Vec<u32> = cands.keys().copied().collect();
            for c in keys {
                if let Some(lst) = cands.get_mut(&c) {
                    let before = lst.len();
                    lst.retain(|(_, w, chs)| {
                        !chs.contains(&c)
                            && (!csr.all_nonneg || fixed_offset + *w <= ub_cost + EPSILON_ALLOWANCE)
                    });
                    if lst.len() != before {
                        changed = true;
                    }
                }
            }

            let mut empty: Vec<u32> = cands
                .iter()
                .filter(|(_, lst)| lst.is_empty())
                .map(|(&c, _)| c)
                .collect();
            while let Some(e) = empty.pop() {
                if cands.remove(&e).is_none() {
                    continue;
                }
                roots.remove(&e);
                changed = true;
                let pkeys: Vec<u32> = cands.keys().copied().collect();
                for p in pkeys {
                    if let Some(lst) = cands.get_mut(&p) {
                        let before = lst.len();
                        lst.retain(|(_, _, chs)| !chs.contains(&e));
                        if lst.len() != before && lst.is_empty() {
                            empty.push(p);
                        }
                    }
                }
            }

            for lst in cands.values_mut() {
                if lst.len() <= 1 {
                    continue;
                }
                lst.sort_by(|a, b| {
                    a.1.total_cmp(&b.1)
                        .then_with(|| a.2.len().cmp(&b.2.len()))
                        .then_with(|| a.0.cmp(&b.0))
                });
                let mut kept: Vec<(u32, f64, FxHashSet<u32>)> = Vec::with_capacity(lst.len());
                for it in lst.drain(..) {
                    let dom = kept
                        .iter()
                        .any(|k| k.1 <= it.1 + 1e-12 && k.2.is_subset(&it.2));
                    if dom {
                        changed = true;
                    } else {
                        kept.push(it);
                    }
                }
                *lst = kept;
            }

            let mut added_r = true;
            while added_r {
                added_r = false;
                let rvec: Vec<u32> = roots.iter().copied().collect();
                for r in rvec {
                    if let Some(lst) = cands.get(&r) {
                        if lst.is_empty() {
                            continue;
                        }
                        let mut inter = lst[0].2.clone();
                        for it in &lst[1..] {
                            inter.retain(|x| it.2.contains(x));
                        }
                        for ch in inter {
                            if cands.contains_key(&ch) && roots.insert(ch) {
                                added_r = true;
                                changed = true;
                            }
                        }
                    }
                }
            }

            if csr.all_nonneg {
                let rvec: Vec<u32> = roots.iter().copied().collect();
                for r in rvec {
                    if let Some(lst) = cands.get_mut(&r) {
                        if let Some(mc) = lst.iter().map(|it| it.1).reduce(f64::min) {
                            if mc > 0.0 {
                                fixed_offset += mc;
                                for it in lst.iter_mut() {
                                    it.1 -= mc;
                                }
                                changed = true;
                            }
                        }
                    }
                }

                let mut pmap: FxHashMap<u32, FxHashSet<u32>> =
                    cands.keys().map(|&c| (c, FxHashSet::default())).collect();
                for (&p, lst) in &cands {
                    for (_, _, chs) in lst {
                        for &ch in chs {
                            if ch != p {
                                if let Some(ps) = pmap.get_mut(&ch) {
                                    ps.insert(p);
                                }
                            }
                        }
                    }
                }
                for (ch, ps) in pmap {
                    if roots.contains(&ch) || ps.len() != 1 {
                        continue;
                    }
                    let p = *ps.iter().next().unwrap();
                    let mc = match cands.get(&ch) {
                        Some(lst) if !lst.is_empty() => {
                            lst.iter().map(|it| it.1).reduce(f64::min).unwrap_or(0.0)
                        }
                        _ => 0.0,
                    };
                    if mc > 0.0 {
                        if let Some(clst) = cands.get_mut(&ch) {
                            for it in clst.iter_mut() {
                                it.1 -= mc;
                            }
                        }
                        if let Some(plst) = cands.get_mut(&p) {
                            for it in plst.iter_mut() {
                                if it.2.contains(&ch) {
                                    it.1 += mc;
                                }
                            }
                        }
                        changed = true;
                    }
                }
            }

            let zs: Vec<u32> = cands
                .iter()
                .filter(|(&c, lst)| {
                    lst.len() == 1 && lst[0].1.abs() == 0.0 && !lst[0].2.contains(&c)
                })
                .map(|(&c, _)| c)
                .collect();
            if !zs.is_empty() {
                let mut rev: FxHashMap<u32, Vec<(u32, usize)>> = FxHashMap::default();
                for (&p, lst) in &cands {
                    for (idx, (_, _, chs)) in lst.iter().enumerate() {
                        for &ch in chs {
                            rev.entry(ch).or_default().push((p, idx));
                        }
                    }
                }
                for z in zs {
                    let z_chs = match cands.get(&z) {
                        Some(lst)
                            if lst.len() == 1
                                && lst[0].1.abs() == 0.0
                                && !lst[0].2.contains(&z) =>
                        {
                            lst[0].2.clone()
                        }
                        _ => continue,
                    };
                    if roots.remove(&z) {
                        for &ch in &z_chs {
                            if cands.contains_key(&ch) {
                                roots.insert(ch);
                            }
                        }
                    }
                    if let Some(occ) = rev.get(&z).cloned() {
                        for (p, idx) in occ {
                            if p == z {
                                continue;
                            }
                            if let Some(plst) = cands.get_mut(&p) {
                                if idx < plst.len() && plst[idx].2.remove(&z) {
                                    for &nz in &z_chs {
                                        plst[idx].2.insert(nz);
                                        rev.entry(nz).or_default().push((p, idx));
                                    }
                                }
                            }
                        }
                    }
                    cands.remove(&z);
                    changed = true;
                }
            }

            let mut reach: FxHashSet<u32> = FxHashSet::default();
            let mut st: Vec<u32> = roots
                .iter()
                .copied()
                .filter(|r| cands.contains_key(r))
                .collect();
            while let Some(u) = st.pop() {
                if !reach.insert(u) {
                    continue;
                }
                if let Some(lst) = cands.get(&u) {
                    for (_, _, chs) in lst {
                        for &ch in chs {
                            if !reach.contains(&ch) {
                                st.push(ch);
                            }
                        }
                    }
                }
            }
            let before_c = cands.len();
            cands.retain(|c, _| reach.contains(c));
            roots.retain(|r| reach.contains(r));
            if cands.len() != before_c {
                changed = true;
            }

            if !changed {
                break;
            }
        }

        let simp_nodes: usize = cands.values().map(|v| v.len()).sum();
        let mut adj: FxHashMap<u32, FxHashSet<u32>> =
            cands.keys().map(|&c| (c, FxHashSet::default())).collect();
        for (&c, lst) in &cands {
            for (_, _, chs) in lst {
                for &ch in chs {
                    if ch != c && adj.contains_key(&ch) {
                        adj.get_mut(&c).unwrap().insert(ch);
                        adj.get_mut(&ch).unwrap().insert(c);
                    }
                }
            }
        }
        (adj, simp_nodes)
    }

    fn build_nice_tree_decomposition(elim_steps: &[(u32, Vec<u32>)]) -> Vec<NiceBagNode> {
        if elim_steps.is_empty() {
            return vec![NiceBagNode {
                bag: Vec::new(),
                kind: NiceBagKind::Leaf,
            }];
        }
        let m = elim_steps.len();
        let mut step_of: FxHashMap<u32, usize> = FxHashMap::default();
        for (i, &(u, _)) in elim_steps.iter().enumerate() {
            step_of.insert(u, i);
        }

        let mut children_of: Vec<Vec<usize>> = vec![Vec::new(); m];
        let mut has_parent = vec![false; m];

        for (i, &(elim_u, ref bag)) in elim_steps.iter().enumerate() {
            let mut min_parent_step = usize::MAX;
            for &v in bag {
                if v == elim_u {
                    continue;
                }
                if let Some(&st_v) = step_of.get(&v) {
                    if st_v > i && st_v < min_parent_step {
                        min_parent_step = st_v;
                    }
                }
            }
            if min_parent_step < m {
                children_of[min_parent_step].push(i);
                has_parent[i] = true;
            }
        }

        for i in 0..(m - 1) {
            if !has_parent[i] {
                children_of[m - 1].push(i);
            }
        }

        let mut nice: Vec<NiceBagNode> = Vec::new();

        fn transition_chain(
            nice: &mut Vec<NiceBagNode>,
            mut cur_idx: usize,
            mut cur_bag: Vec<u32>,
            target_bag: &[u32],
        ) -> usize {
            let to_forget: Vec<u32> = cur_bag
                .iter()
                .copied()
                .filter(|x| target_bag.binary_search(x).is_err())
                .collect();
            for v in to_forget {
                cur_bag.retain(|&x| x != v);
                let nxt = nice.len();
                nice.push(NiceBagNode {
                    bag: cur_bag.clone(),
                    kind: NiceBagKind::Forget {
                        child: cur_idx,
                        vertex: v,
                    },
                });
                cur_idx = nxt;
            }
            let to_intro: Vec<u32> = target_bag
                .iter()
                .copied()
                .filter(|x| cur_bag.binary_search(x).is_err())
                .collect();
            for v in to_intro {
                cur_bag.push(v);
                cur_bag.sort_unstable();
                let nxt = nice.len();
                nice.push(NiceBagNode {
                    bag: cur_bag.clone(),
                    kind: NiceBagKind::Introduce {
                        child: cur_idx,
                        vertex: v,
                    },
                });
                cur_idx = nxt;
            }
            cur_idx
        }

        fn build_rec(
            b_idx: usize,
            elim_steps: &[(u32, Vec<u32>)],
            children_of: &[Vec<usize>],
            nice: &mut Vec<NiceBagNode>,
        ) -> usize {
            let target = &elim_steps[b_idx].1;
            let chs = &children_of[b_idx];
            if chs.is_empty() {
                let leaf_idx = nice.len();
                nice.push(NiceBagNode {
                    bag: Vec::new(),
                    kind: NiceBagKind::Leaf,
                });
                return transition_chain(nice, leaf_idx, Vec::new(), target);
            }
            let first_raw = build_rec(chs[0], elim_steps, children_of, nice);
            let first_bag = nice[first_raw].bag.clone();
            let mut acc_idx = transition_chain(nice, first_raw, first_bag, target);
            for &c_sub in &chs[1..] {
                let r_raw = build_rec(c_sub, elim_steps, children_of, nice);
                let r_bag = nice[r_raw].bag.clone();
                let r_aligned = transition_chain(nice, r_raw, r_bag, target);
                let join_idx = nice.len();
                nice.push(NiceBagNode {
                    bag: target.clone(),
                    kind: NiceBagKind::Join {
                        left: acc_idx,
                        right: r_aligned,
                    },
                });
                acc_idx = join_idx;
            }
            acc_idx
        }

        let root_bag_idx = build_rec(m - 1, elim_steps, &children_of, &mut nice);
        let root_bag = nice[root_bag_idx].bag.clone();
        let _final_empty = transition_chain(&mut nice, root_bag_idx, root_bag, &[]);
        nice
    }

    #[inline]
    fn close_reach_bits(mut bits: u64, k: usize) -> Option<u64> {
        for mid in 0..k {
            for i in 0..k {
                if (bits & (1u64 << (i * k + mid))) != 0 {
                    for j in 0..k {
                        if (bits & (1u64 << (mid * k + j))) != 0 {
                            if i == j {
                                return None;
                            }
                            bits |= 1u64 << (i * k + j);
                        }
                    }
                }
            }
        }
        for d in 0..k {
            if (bits & (1u64 << (d * k + d))) != 0 {
                return None;
            }
        }
        Some(bits)
    }

    fn solve_bounded_tw_exact_dp(
        csr: &CsrConeGraph,
        elim_steps: &[(u32, Vec<u32>)],
    ) -> Option<Vec<u32>> {
        if csr.num_classes == 0 || csr.num_classes > TW_EXACT_CLASS_CAP {
            return None;
        }
        for c in 0..(csr.num_classes as u32) {
            if csr.class_nodes(c).len() > TW_EXACT_CAND_CAP {
                return None;
            }
        }
        let nice = Self::build_nice_tree_decomposition(elim_steps);
        let root_set: FxHashSet<u32> = csr.roots.iter().copied().collect();
        let mut tables: Vec<FxHashMap<BagSummaryKey, BagDpEntry>> = Vec::with_capacity(nice.len());

        for node in &nice {
            let bag = &node.bag;
            let k = bag.len();
            if k > 8 {
                return None;
            }
            let mut next_tbl: FxHashMap<BagSummaryKey, BagDpEntry> = FxHashMap::default();

            match node.kind {
                NiceBagKind::Leaf => {
                    next_tbl.insert(
                        BagSummaryKey {
                            choices: Vec::new(),
                            reach_bits: 0,
                        },
                        BagDpEntry {
                            cost: 0.0,
                            assigned: Vec::new(),
                        },
                    );
                }
                NiceBagKind::Introduce { child, vertex } => {
                    let pos = bag.binary_search(&vertex).ok()?;
                    let child_bag = &nice[child].bag;
                    let ck = child_bag.len();
                    let rng = csr.class_nodes(vertex);
                    let num_cands = rng.len();

                    for (ckey, centry) in &tables[child] {
                        if !root_set.contains(&vertex) {
                            let mut ok_inact = true;
                            for (ci_idx, &w_v) in child_bag.iter().enumerate() {
                                let w_ch = ckey.choices[ci_idx];
                                if w_ch > 0 {
                                    let w_nid = csr.class_nodes(w_v).start + (w_ch as u32 - 1);
                                    if csr.children(w_nid).binary_search(&vertex).is_ok() {
                                        ok_inact = false;
                                        break;
                                    }
                                }
                            }
                            if ok_inact {
                                let mut n_choices = Vec::with_capacity(k);
                                n_choices.extend_from_slice(&ckey.choices[..pos]);
                                n_choices.push(0);
                                n_choices.extend_from_slice(&ckey.choices[pos..]);

                                let mut n_bits = 0u64;
                                for r in 0..ck {
                                    let nr = if r < pos { r } else { r + 1 };
                                    for c_col in 0..ck {
                                        if (ckey.reach_bits & (1u64 << (r * ck + c_col))) != 0 {
                                            let nc = if c_col < pos { c_col } else { c_col + 1 };
                                            n_bits |= 1u64 << (nr * k + nc);
                                        }
                                    }
                                }
                                let nkey = BagSummaryKey {
                                    choices: n_choices,
                                    reach_bits: n_bits,
                                };
                                match next_tbl.get_mut(&nkey) {
                                    Some(ex) if centry.cost < ex.cost => {
                                        *ex = centry.clone();
                                    }
                                    None => {
                                        next_tbl.insert(nkey, centry.clone());
                                    }
                                    _ => {}
                                }
                            }
                        }

                        for j in 0..num_cands {
                            let u_nid = rng.start + (j as u32);
                            let u_chs = csr.children(u_nid);
                            let mut ok_act = true;
                            let mut base_bits = 0u64;

                            for r in 0..ck {
                                let nr = if r < pos { r } else { r + 1 };
                                for c_col in 0..ck {
                                    if (ckey.reach_bits & (1u64 << (r * ck + c_col))) != 0 {
                                        let nc = if c_col < pos { c_col } else { c_col + 1 };
                                        base_bits |= 1u64 << (nr * k + nc);
                                    }
                                }
                            }

                            for (ci_idx, &w_v) in child_bag.iter().enumerate() {
                                let nw_idx = if ci_idx < pos { ci_idx } else { ci_idx + 1 };
                                let w_ch = ckey.choices[ci_idx];
                                if u_chs.binary_search(&w_v).is_ok() {
                                    if w_ch == 0 {
                                        ok_act = false;
                                        break;
                                    }
                                    base_bits |= 1u64 << (pos * k + nw_idx);
                                }
                                if w_ch > 0 {
                                    let w_nid = csr.class_nodes(w_v).start + (w_ch as u32 - 1);
                                    if csr.children(w_nid).binary_search(&vertex).is_ok() {
                                        base_bits |= 1u64 << (nw_idx * k + pos);
                                    }
                                }
                            }
                            if !ok_act {
                                continue;
                            }
                            let closed_bits = match Self::close_reach_bits(base_bits, k) {
                                Some(b) => b,
                                None => continue,
                            };

                            let mut n_choices = Vec::with_capacity(k);
                            n_choices.extend_from_slice(&ckey.choices[..pos]);
                            n_choices.push((j + 1) as u8);
                            n_choices.extend_from_slice(&ckey.choices[pos..]);

                            let n_cost = centry.cost + csr.node_cost[u_nid as usize];
                            let mut n_assigned = centry.assigned.clone();
                            n_assigned.push((vertex, u_nid));

                            let nkey = BagSummaryKey {
                                choices: n_choices,
                                reach_bits: closed_bits,
                            };
                            match next_tbl.get_mut(&nkey) {
                                Some(ex) if n_cost < ex.cost => {
                                    ex.cost = n_cost;
                                    ex.assigned = n_assigned;
                                }
                                None => {
                                    next_tbl.insert(
                                        nkey,
                                        BagDpEntry {
                                            cost: n_cost,
                                            assigned: n_assigned,
                                        },
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                }
                NiceBagKind::Forget { child, vertex } => {
                    let child_bag = &nice[child].bag;
                    let ck = child_bag.len();
                    let pos = child_bag.binary_search(&vertex).ok()?;

                    for (ckey, centry) in &tables[child] {
                        if root_set.contains(&vertex) && ckey.choices[pos] == 0 {
                            continue;
                        }
                        let mut n_choices = Vec::with_capacity(k);
                        for (idx, &val) in ckey.choices.iter().enumerate() {
                            if idx != pos {
                                n_choices.push(val);
                            }
                        }
                        let mut n_bits = 0u64;
                        for r in 0..ck {
                            if r == pos {
                                continue;
                            }
                            let nr = if r < pos { r } else { r - 1 };
                            for c_col in 0..ck {
                                if c_col == pos {
                                    continue;
                                }
                                if (ckey.reach_bits & (1u64 << (r * ck + c_col))) != 0 {
                                    let nc = if c_col < pos { c_col } else { c_col - 1 };
                                    n_bits |= 1u64 << (nr * k + nc);
                                }
                            }
                        }
                        let nkey = BagSummaryKey {
                            choices: n_choices,
                            reach_bits: n_bits,
                        };
                        match next_tbl.get_mut(&nkey) {
                            Some(ex) if centry.cost < ex.cost => {
                                *ex = centry.clone();
                            }
                            None => {
                                next_tbl.insert(nkey, centry.clone());
                            }
                            _ => {}
                        }
                    }
                }
                NiceBagKind::Join { left, right } => {
                    let mut left_by_ch: FxHashMap<&[u8], Vec<(u64, &BagDpEntry)>> =
                        FxHashMap::default();
                    for (lk, le) in &tables[left] {
                        left_by_ch
                            .entry(lk.choices.as_slice())
                            .or_default()
                            .push((lk.reach_bits, le));
                    }
                    for (rk, re) in &tables[right] {
                        let Some(l_list) = left_by_ch.get(rk.choices.as_slice()) else {
                            continue;
                        };
                        let mut bag_cost = 0.0_f64;
                        for (idx, &v_u32) in bag.iter().enumerate() {
                            let ch_val = rk.choices[idx];
                            if ch_val > 0 {
                                let nid = csr.class_nodes(v_u32).start + (ch_val as u32 - 1);
                                bag_cost += csr.node_cost[nid as usize];
                            }
                        }
                        for &(l_bits, le) in l_list {
                            let Some(closed_bits) =
                                Self::close_reach_bits(l_bits | rk.reach_bits, k)
                            else {
                                continue;
                            };
                            let merged_cost = le.cost + re.cost - bag_cost;
                            let nkey = BagSummaryKey {
                                choices: rk.choices.clone(),
                                reach_bits: closed_bits,
                            };
                            let should_write = match next_tbl.get(&nkey) {
                                Some(ex) => merged_cost < ex.cost,
                                None => true,
                            };
                            if should_write {
                                let mut merged_assign = le.assigned.clone();
                                for &(cv, cnid) in &re.assigned {
                                    if !merged_assign.iter().any(|&(x, _)| x == cv) {
                                        merged_assign.push((cv, cnid));
                                    }
                                }
                                next_tbl.insert(
                                    nkey,
                                    BagDpEntry {
                                        cost: merged_cost,
                                        assigned: merged_assign,
                                    },
                                );
                            }
                        }
                    }
                }
            }

            if next_tbl.len() > TW_EXACT_STATE_CAP {
                return None;
            }
            tables.push(next_tbl);
        }

        let final_tbl = tables.last()?;
        let empty_key = BagSummaryKey {
            choices: Vec::new(),
            reach_bits: 0,
        };
        let best_entry = final_tbl.get(&empty_key)?;
        let mut out_choices = vec![INVALID_U32; csr.num_classes];
        for &(cv, cnid) in &best_entry.assigned {
            out_choices[cv as usize] = cnid;
        }
        Some(out_choices)
    }

    fn try_exact_coupled_hub_cover_bnb(
        csr: &CsrConeGraph,
        incumbent_choices: &[u32],
        incumbent_cost: f64,
        scratch: &mut CsrEvalScratch,
    ) -> Option<(Vec<u32>, f64)> {
        if !csr.all_nonneg || csr.roots.len() != 1 {
            return None;
        }
        let root_c = csr.roots[0];
        let root_rng = csr.class_nodes(root_c);
        if root_rng.len() != 1 {
            return None;
        }
        let root_nid = root_rng.start;
        let root_chs = csr.children(root_nid);

        let mut zero_leaf = vec![false; csr.num_classes];
        let mut pure_pos_leaf = vec![false; csr.num_classes];
        for c in 0..(csr.num_classes as u32) {
            let rng = csr.class_nodes(c);
            if rng.len() == 1 && csr.children(rng.start).is_empty() {
                let w = csr.node_cost[rng.start as usize];
                if w == 0.0 {
                    zero_leaf[c as usize] = true;
                } else if w > 0.0 {
                    pure_pos_leaf[c as usize] = true;
                }
            }
        }

        let mut ambig_elems: Vec<u32> = Vec::new();
        let mut fixed_cost = csr.node_cost[root_nid as usize];
        let mut out_choices = incumbent_choices.to_vec();
        out_choices[root_c as usize] = root_nid;

        for &ch in root_chs {
            let rng = csr.class_nodes(ch);
            if rng.is_empty() {
                return None;
            }
            if rng.len() == 1 {
                let only_nid = rng.start;
                out_choices[ch as usize] = only_nid;
                let mut nz_cnt = 0usize;
                let mut single_h = INVALID_U32;
                for &gch in csr.children(only_nid) {
                    if !zero_leaf[gch as usize] {
                        nz_cnt += 1;
                        single_h = gch;
                    }
                }
                if nz_cnt == 0 {
                    fixed_cost += csr.node_cost[only_nid as usize];
                } else if nz_cnt == 1
                    && pure_pos_leaf[single_h as usize]
                    && csr.node_cost[only_nid as usize] == 0.0
                {
                    ambig_elems.push(ch);
                } else {
                    return None;
                }
            } else {
                ambig_elems.push(ch);
            }
        }

        let m = ambig_elems.len();
        if m < 4 || m > 128 {
            return None;
        }

        let mut hub_map: FxHashMap<u32, (f64, u128, Vec<(usize, u32)>)> = FxHashMap::default();
        for (ei, &ec) in ambig_elems.iter().enumerate() {
            let mut has_hub_cand = false;
            for nid in csr.class_nodes(ec) {
                if csr.node_cost[nid as usize] != 0.0 {
                    continue;
                }
                let mut nz_h = INVALID_U32;
                let mut ok = true;
                for &gch in csr.children(nid) {
                    if zero_leaf[gch as usize] {
                        continue;
                    }
                    if pure_pos_leaf[gch as usize] && nz_h == INVALID_U32 {
                        nz_h = gch;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && nz_h != INVALID_U32 {
                    has_hub_cand = true;
                    let hw = csr.node_cost[csr.class_nodes(nz_h).start as usize];
                    let ent = hub_map
                        .entry(nz_h)
                        .or_insert_with(|| (hw, 0u128, Vec::new()));
                    let bit = 1u128 << ei;
                    if (ent.1 & bit) == 0 {
                        ent.1 |= bit;
                        ent.2.push((ei, nid));
                    }
                }
            }
            if !has_hub_cand {
                return None;
            }
        }

        let mut by_mask: FxHashMap<u128, (f64, u32, Vec<(usize, u32)>)> = FxHashMap::default();
        for (h, (hw, mask, cmap)) in hub_map {
            if mask == 0 {
                continue;
            }
            match by_mask.get_mut(&mask) {
                Some(prev) => {
                    if hw < prev.0 || (hw == prev.0 && h < prev.1) {
                        *prev = (hw, h, cmap);
                    }
                }
                None => {
                    by_mask.insert(mask, (hw, h, cmap));
                }
            }
        }

        let mut hubs: Vec<(u32, f64, u128, u32, Vec<(usize, u32)>)> = by_mask
            .into_iter()
            .map(|(mask, (hw, h, cmap))| (mask.count_ones(), hw, mask, h, cmap))
            .collect();
        hubs.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then_with(|| a.1.total_cmp(&b.1))
                .then_with(|| a.3.cmp(&b.3))
        });
        if hubs.is_empty() {
            return None;
        }

        let max_cov = hubs[0].0 as usize;
        let min_hw = hubs.iter().map(|x| x.1).reduce(f64::min).unwrap_or(1.0);
        let full_mask: u128 = if m == 128 { u128::MAX } else { (1u128 << m) - 1 };

        let mut cov_by_elem: Vec<Vec<usize>> = vec![Vec::new(); m];
        for (ki, &(_, _, mask, _, _)) in hubs.iter().enumerate() {
            let mut mm = mask;
            while mm != 0 {
                let tz = mm.trailing_zeros() as usize;
                cov_by_elem[tz].push(ki);
                mm &= mm - 1;
            }
        }
        if cov_by_elem.iter().any(|v| v.is_empty()) {
            return None;
        }

        struct BnbState<'a> {
            hubs: &'a [(u32, f64, u128, u32, Vec<(usize, u32)>)],
            cov_by_elem: &'a [Vec<usize>],
            max_cov: usize,
            min_hw: f64,
            forbid: Vec<bool>,
            best_cost: f64,
            best_pick: Option<Vec<usize>>,
            chosen: Vec<usize>,
            nodes: usize,
        }

        fn bnb_dfs(st: &mut BnbState<'_>, rem_mask: u128, cur_cost: f64) {
            if rem_mask == 0 {
                if cur_cost + EPSILON_ALLOWANCE < st.best_cost {
                    st.best_cost = cur_cost;
                    st.best_pick = Some(st.chosen.clone());
                }
                return;
            }
            let rem_cnt = rem_mask.count_ones() as usize;
            let lb_steps = (rem_cnt + st.max_cov - 1) / st.max_cov;
            if cur_cost + (lb_steps as f64) * st.min_hw + EPSILON_ALLOWANCE >= st.best_cost {
                return;
            }
            st.nodes += 1;
            if st.nodes > MAX_BNB_NODES {
                return;
            }

            let mut best_e = 0usize;
            let mut best_deg = usize::MAX;
            let mut mm = rem_mask;
            while mm != 0 {
                let e = mm.trailing_zeros() as usize;
                let deg = st.cov_by_elem[e].len();
                if deg < best_deg {
                    best_deg = deg;
                    best_e = e;
                    if deg <= 2 {
                        break;
                    }
                }
                mm &= mm - 1;
            }

            let mut newly_forbidden: Vec<usize> = Vec::with_capacity(st.cov_by_elem[best_e].len());
            for &ki in &st.cov_by_elem[best_e] {
                if st.forbid[ki] {
                    continue;
                }
                let hw = st.hubs[ki].1;
                if cur_cost + hw + EPSILON_ALLOWANCE < st.best_cost {
                    st.chosen.push(ki);
                    bnb_dfs(st, rem_mask & !st.hubs[ki].2, cur_cost + hw);
                    st.chosen.pop();
                }
                st.forbid[ki] = true;
                newly_forbidden.push(ki);
            }
            for ki in newly_forbidden {
                st.forbid[ki] = false;
            }
        }

        let mut bnb = BnbState {
            hubs: &hubs,
            cov_by_elem: &cov_by_elem,
            max_cov,
            min_hw,
            forbid: vec![false; hubs.len()],
            best_cost: incumbent_cost - fixed_cost,
            best_pick: None,
            chosen: Vec::with_capacity(16),
            nodes: 0,
        };
        bnb_dfs(&mut bnb, full_mask, 0.0);

        let picked = bnb.best_pick?;
        let mut assigned_elem = vec![false; m];
        for &ki in &picked {
            let h_cid = hubs[ki].3;
            out_choices[h_cid as usize] = csr.class_nodes(h_cid).start;
            for &(ei, enid) in &hubs[ki].4 {
                if !assigned_elem[ei] {
                    assigned_elem[ei] = true;
                    out_choices[ambig_elems[ei] as usize] = enid;
                }
            }
        }
        let verified_cost = Self::evaluate_csr_dag(csr, &out_choices, scratch)?;
        if verified_cost + EPSILON_ALLOWANCE < incumbent_cost {
            Some((out_choices, verified_cost))
        } else {
            None
        }
    }

    fn reachable_bottom_up_bounds(csr: &CsrConeGraph) -> Vec<f64> {
        let mut bu = vec![f64::INFINITY; csr.num_classes];
        let mut changed = true;
        while changed {
            changed = false;
            for c in 0..(csr.num_classes as u32) {
                let ci = c as usize;
                for nid in csr.class_nodes(c) {
                    let mut sum = csr.node_cost[nid as usize];
                    let mut all_ready = true;
                    for &ch in csr.raw_children(nid) {
                        let ch_b = bu[ch as usize];
                        if ch_b.is_finite() {
                            sum += ch_b;
                        } else {
                            all_ready = false;
                            break;
                        }
                    }
                    if all_ready && sum + EPSILON_ALLOWANCE < bu[ci] {
                        bu[ci] = sum;
                        changed = true;
                    }
                }
            }
        }
        bu
    }

    fn candidate_cone_residual_cost(
        csr: &CsrConeGraph,
        bu_bounds: &[f64],
        owner: u32,
        hub: u32,
        nid: u32,
    ) -> f64 {
        let mut res = csr.node_cost[nid as usize];
        for &ch in csr.children(nid) {
            if ch == hub || ch == owner {
                continue;
            }
            let b = bu_bounds[ch as usize];
            if b.is_finite() {
                res += b;
            } else {
                res += UNBOUNDED_PENALTY;
            }
        }
        res
    }

    fn evaluate_csr_dag(
        csr: &CsrConeGraph,
        choices: &[u32],
        scratch: &mut CsrEvalScratch,
    ) -> Option<f64> {
        scratch.clear_full_colors();
        scratch.postorder.clear();
        scratch.stack.clear();

        for &rt in &csr.roots {
            if scratch.color[rt as usize] == 2 {
                continue;
            }
            let nid = choices[rt as usize];
            if nid == INVALID_U32 {
                scratch.clear_full_colors();
                return None;
            }
            scratch.color[rt as usize] = 1;
            scratch.touched.push(rt);
            scratch.stack.push((rt, 0));

            while let Some((cid, idx)) = scratch.stack.last_mut() {
                let c_cur = *cid;
                let nid_cur = choices[c_cur as usize];
                let chs = csr.children(nid_cur);
                if (*idx as usize) < chs.len() {
                    let ch = chs[*idx as usize];
                    *idx += 1;
                    match scratch.color[ch as usize] {
                        1 => {
                            scratch.clear_full_colors();
                            return None;
                        }
                        2 => {}
                        _ => {
                            let ch_nid = choices[ch as usize];
                            if ch_nid == INVALID_U32 {
                                scratch.clear_full_colors();
                                return None;
                            }
                            scratch.color[ch as usize] = 1;
                            scratch.touched.push(ch);
                            scratch.stack.push((ch, 0));
                        }
                    }
                } else {
                    scratch.color[c_cur as usize] = 2;
                    scratch.postorder.push(c_cur);
                    scratch.stack.pop();
                }
            }
        }

        let mut total = 0.0_f64;
        for &cid in &scratch.postorder {
            total += csr.node_cost[choices[cid as usize] as usize];
        }
        Some(total)
    }

    fn evaluate_csr_dag_and_tree(
        csr: &CsrConeGraph,
        choices: &[u32],
        scratch: &mut CsrEvalScratch,
    ) -> Option<(f64, f64)> {
        let dag = Self::evaluate_csr_dag(csr, choices, scratch)?;
        for &cid in &scratch.postorder {
            let nid = choices[cid as usize];
            let mut t = csr.node_cost[nid as usize];
            for &ch in csr.raw_children(nid) {
                t += scratch.tree_memo[ch as usize];
            }
            scratch.tree_memo[cid as usize] = t;
        }
        let mut tree = 0.0_f64;
        for &rt in &csr.roots {
            tree += scratch.tree_memo[rt as usize];
        }
        Some((dag, tree))
    }

    fn prepare_sink_residual(
        csr: &CsrConeGraph,
        choices: &[u32],
        sink_c: u32,
        scratch: &mut CsrEvalScratch,
    ) -> f64 {
        scratch.epoch = scratch.epoch.wrapping_add(1);
        if scratch.epoch == 0 {
            scratch.in_base_epoch.fill(0);
            scratch.can_reach_c_epoch.fill(0);
            scratch.epoch = 1;
        }
        let ep = scratch.epoch;
        scratch.base_postorder.clear();
        scratch.stack.clear();

        for &rt in &csr.roots {
            if scratch.in_base_epoch[rt as usize] == ep {
                continue;
            }
            scratch.in_base_epoch[rt as usize] = ep;
            scratch.stack.push((rt, 0));

            while let Some((cid, idx)) = scratch.stack.last_mut() {
                let c_cur = *cid;
                if c_cur == sink_c {
                    scratch.base_postorder.push(c_cur);
                    scratch.stack.pop();
                    continue;
                }
                let chs = csr.children(choices[c_cur as usize]);
                if (*idx as usize) < chs.len() {
                    let ch = chs[*idx as usize];
                    *idx += 1;
                    if scratch.in_base_epoch[ch as usize] != ep {
                        scratch.in_base_epoch[ch as usize] = ep;
                        scratch.stack.push((ch, 0));
                    }
                } else {
                    scratch.base_postorder.push(c_cur);
                    scratch.stack.pop();
                }
            }
        }

        let mut base_cost = 0.0_f64;
        scratch.can_reach_c_epoch[sink_c as usize] = ep;
        for &x in &scratch.base_postorder {
            if x == sink_c {
                continue;
            }
            let nid = choices[x as usize];
            base_cost += csr.node_cost[nid as usize];
            for &ch in csr.children(nid) {
                if scratch.can_reach_c_epoch[ch as usize] == ep {
                    scratch.can_reach_c_epoch[x as usize] = ep;
                    break;
                }
            }
        }
        base_cost
    }

    fn evaluate_incremental_extra(
        csr: &CsrConeGraph,
        choices: &[u32],
        base_plus_nid: f64,
        best_cost: f64,
        scratch: &mut CsrEvalScratch,
    ) -> Option<f64> {
        let ep = scratch.epoch;
        scratch.clear_delta_colors();
        scratch.stack.clear();
        let mut delta_cost = 0.0_f64;

        for i in 0..scratch.extra_roots.len() {
            let rt = scratch.extra_roots[i];
            if scratch.delta_color[rt as usize] == 2 {
                continue;
            }
            let rt_nid = choices[rt as usize];
            if rt_nid == INVALID_U32 {
                scratch.clear_delta_colors();
                return None;
            }
            scratch.delta_color[rt as usize] = 1;
            scratch.delta_touched.push(rt);
            scratch.stack.push((rt, 0));

            while let Some((cid, idx)) = scratch.stack.last_mut() {
                let c_cur = *cid;
                let chs = csr.children(choices[c_cur as usize]);
                if (*idx as usize) < chs.len() {
                    let ch = chs[*idx as usize];
                    *idx += 1;
                    if scratch.in_base_epoch[ch as usize] == ep {
                        if scratch.can_reach_c_epoch[ch as usize] == ep {
                            scratch.clear_delta_colors();
                            return None;
                        }
                    } else {
                        match scratch.delta_color[ch as usize] {
                            1 => {
                                scratch.clear_delta_colors();
                                return None;
                            }
                            2 => {}
                            _ => {
                                let ch_nid = choices[ch as usize];
                                if ch_nid == INVALID_U32 {
                                    scratch.clear_delta_colors();
                                    return None;
                                }
                                scratch.delta_color[ch as usize] = 1;
                                scratch.delta_touched.push(ch);
                                scratch.stack.push((ch, 0));
                            }
                        }
                    }
                } else {
                    scratch.delta_color[c_cur as usize] = 2;
                    delta_cost += csr.node_cost[choices[c_cur as usize] as usize];
                    if csr.all_nonneg && base_plus_nid + delta_cost + EPSILON_ALLOWANCE >= best_cost
                    {
                        scratch.clear_delta_colors();
                        return None;
                    }
                    scratch.stack.pop();
                }
            }
        }

        scratch.clear_delta_colors();
        Some(base_plus_nid + delta_cost)
    }

    fn deterministic_cone_hubs(
        csr: &CsrConeGraph,
        nid: u32,
        owner: u32,
        max_hops: usize,
    ) -> Vec<u32> {
        let mut hubs: Vec<u32> = Vec::new();
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut frontier: Vec<(u32, usize)> = Vec::new();

        for &ch in csr.children(nid) {
            if ch != owner {
                frontier.push((ch, 1));
            }
        }

        while let Some((cur, depth)) = frontier.pop() {
            if !seen.insert(cur) {
                continue;
            }
            hubs.push(cur);
            if depth < max_hops {
                let rng = csr.class_nodes(cur);
                if rng.len() == 1 {
                    for &nxt in csr.children(rng.start) {
                        if !seen.contains(&nxt) {
                            frontier.push((nxt, depth + 1));
                        }
                    }
                }
            }
        }
        hubs
    }

    #[inline]
    fn strictly_improves_f64(candidate: f64, incumbent: f64) -> bool {
        candidate + EPSILON_ALLOWANCE < incumbent
    }

    fn emit_reachable_result(
        csr: &CsrConeGraph,
        choices_u32: &[u32],
        scratch: &mut CsrEvalScratch,
        fallback: ExtractionResult,
    ) -> ExtractionResult {
        if Self::evaluate_csr_dag(csr, choices_u32, scratch).is_none() {
            return fallback;
        }
        let mut result = ExtractionResult::default();
        for &ci_u32 in &scratch.postorder {
            let ci = ci_u32 as usize;
            let dn = choices_u32[ci];
            if dn != INVALID_U32 {
                result.choose(csr.class_ids[ci].clone(), csr.node_ids[dn as usize].clone());
            }
        }
        result
    }

    pub fn extract_with_diagnostics(
        &self,
        egraph: &EGraph,
        roots: &[ClassId],
        compute_simp_tw: bool,
    ) -> (ExtractionResult, Tw4DpDiagnostics) {
        let mut diag = Tw4DpDiagnostics::default();
        let fg_res = FasterGreedyDagExtractor.extract(egraph, roots);
        if roots.is_empty() {
            return (fg_res, diag);
        }
        for rt in roots {
            if !egraph.classes().contains_key(rt) {
                return (fg_res, diag);
            }
        }

        let cone = Self::reachable_cone_from_roots(egraph, roots);
        if cone.is_empty() {
            return (fg_res, diag);
        }

        let mut cone_cids: Vec<ClassId> = cone.into_iter().collect();
        cone_cids.sort();
        let num_classes = cone_cids.len();

        let mut cid_to_u32: FxHashMap<ClassId, u32> =
            FxHashMap::with_capacity_and_hasher(num_classes, Default::default());
        for (i, cid) in cone_cids.iter().enumerate() {
            cid_to_u32.insert(cid.clone(), i as u32);
        }

        let mut roots_u32: Vec<u32> = Vec::with_capacity(roots.len());
        for rt in roots {
            if let Some(&ri) = cid_to_u32.get(rt) {
                if !roots_u32.contains(&ri) {
                    roots_u32.push(ri);
                }
            }
        }

        let bu_res = FasterBottomUpExtractor.extract(egraph, roots);

        let mut class_node_offsets: Vec<u32> = Vec::with_capacity(num_classes + 1);
        let mut node_ids: Vec<NodeId> = Vec::new();
        let mut node_cost: Vec<f64> = Vec::new();
        let mut child_offsets: Vec<u32> = Vec::new();
        let mut child_cids: Vec<u32> = Vec::new();
        let mut raw_child_offsets: Vec<u32> = Vec::new();
        let mut raw_child_cids: Vec<u32> = Vec::new();
        let mut min_class_cost: Vec<f64> = vec![f64::INFINITY; num_classes];
        let mut fg_choices_u32: Vec<u32> = vec![INVALID_U32; num_classes];
        let mut bu_choices_u32: Vec<u32> = vec![INVALID_U32; num_classes];
        let mut ambig_cids: Vec<u32> = Vec::new();
        let mut all_nonneg = true;

        for (ci, cid) in cone_cids.iter().enumerate() {
            let c_u32 = ci as u32;
            class_node_offsets.push(node_ids.len() as u32);
            if let Some(cls) = egraph.classes().get(cid) {
                let fg_ext = fg_res.choices.get(cid);
                let bu_ext = bu_res.choices.get(cid);
                for nid in &cls.nodes {
                    let node = &egraph[nid];
                    let mut raw_ch: Vec<u32> = Vec::with_capacity(node.children.len());
                    let mut self_loop = false;
                    let mut outside_cone = false;
                    for ch in &node.children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if ch_cid == cid {
                            self_loop = true;
                            break;
                        }
                        if let Some(&chi) = cid_to_u32.get(ch_cid) {
                            raw_ch.push(chi);
                        } else {
                            outside_cone = true;
                            break;
                        }
                    }
                    if self_loop || outside_cone {
                        continue;
                    }
                    let mut ch_vec = raw_ch.clone();
                    ch_vec.sort_unstable();
                    ch_vec.dedup();
                    let dense_nid = node_ids.len() as u32;
                    let w = node.cost.into_inner();
                    if w < 0.0 {
                        all_nonneg = false;
                    }
                    if w < min_class_cost[ci] {
                        min_class_cost[ci] = w;
                    }
                    node_ids.push(nid.clone());
                    node_cost.push(w);
                    child_offsets.push(child_cids.len() as u32);
                    child_cids.extend(ch_vec);
                    raw_child_offsets.push(raw_child_cids.len() as u32);
                    raw_child_cids.extend(raw_ch);
                    if fg_ext == Some(nid) {
                        fg_choices_u32[ci] = dense_nid;
                    }
                    if bu_ext == Some(nid) {
                        bu_choices_u32[ci] = dense_nid;
                    }
                }
            }
            let start = class_node_offsets[ci];
            let end = node_ids.len() as u32;
            if fg_choices_u32[ci] == INVALID_U32 && start < end {
                fg_choices_u32[ci] = start;
            }
            if bu_choices_u32[ci] == INVALID_U32 && start < end {
                bu_choices_u32[ci] = start;
            }
            if end - start > 1 {
                ambig_cids.push(c_u32);
            }
        }
        class_node_offsets.push(node_ids.len() as u32);
        child_offsets.push(child_cids.len() as u32);
        raw_child_offsets.push(raw_child_cids.len() as u32);
        for mc in &mut min_class_cost {
            if !mc.is_finite() {
                *mc = 0.0;
            }
        }

        diag.raw_classes = num_classes;
        diag.raw_nodes = node_ids.len();

        let csr = CsrConeGraph {
            num_classes,
            roots: roots_u32,
            class_ids: cone_cids,
            class_node_offsets,
            node_ids,
            node_cost,
            child_offsets,
            child_cids,
            raw_child_offsets,
            raw_child_cids,
            min_class_cost,
            all_nonneg,
        };

        let mut scratch = CsrEvalScratch::new(num_classes);

        let fg_eval = Self::evaluate_csr_dag_and_tree(&csr, &fg_choices_u32, &mut scratch);
        let bu_eval = Self::evaluate_csr_dag_and_tree(&csr, &bu_choices_u32, &mut scratch);
        let (mut choices_u32, mut best_cost, fallback_res) = match (fg_eval, bu_eval) {
            (Some((fg_d, fg_t)), Some((bu_d, bu_t))) => {
                if bu_d + EPSILON_ALLOWANCE < fg_d
                    || ((bu_d - fg_d).abs() <= EPSILON_ALLOWANCE && bu_t + EPSILON_ALLOWANCE < fg_t)
                {
                    (bu_choices_u32, bu_d, bu_res)
                } else {
                    (fg_choices_u32, fg_d, fg_res)
                }
            }
            (Some((fg_d, _)), None) => (fg_choices_u32, fg_d, fg_res),
            (None, Some((bu_d, _))) => (bu_choices_u32, bu_d, bu_res),
            (None, None) => return (fg_res, diag),
        };

        if num_classes <= TW_EXACT_CLASS_CAP || compute_simp_tw {
            let mut raw_adj: FxHashMap<u32, FxHashSet<u32>> = (0..(num_classes as u32))
                .map(|c| (c, FxHashSet::default()))
                .collect();
            for c in 0..(num_classes as u32) {
                for nid in csr.class_nodes(c) {
                    for &ch in csr.children(nid) {
                        if ch != c {
                            raw_adj.get_mut(&c).unwrap().insert(ch);
                            raw_adj.get_mut(&ch).unwrap().insert(c);
                        }
                    }
                }
            }
            let (rtw, rbag, rsteps) = Self::min_fill_decomposition_from_adj(&raw_adj);
            diag.raw_treewidth = rtw;
            diag.raw_max_bag = rbag;

            if compute_simp_tw {
                let (sadj, snodes) = Self::sun_zhang_simplify_adj(&csr, best_cost);
                let (stw, sbag, _) = Self::min_fill_decomposition_from_adj(&sadj);
                diag.simp_classes = sadj.len();
                diag.simp_nodes = snodes;
                diag.simp_treewidth = stw;
                diag.simp_max_bag = sbag;
            }

            if num_classes <= TW_EXACT_CLASS_CAP && rtw <= TW_EXACT_WIDTH_CAP && !ambig_cids.is_empty()
            {
                if let Some(dp_choices) = Self::solve_bounded_tw_exact_dp(&csr, &rsteps) {
                    if let Some(dp_cost) = Self::evaluate_csr_dag(&csr, &dp_choices, &mut scratch) {
                        diag.exact_bag_dp_used = true;
                        if Self::strictly_improves_f64(dp_cost, best_cost) {
                            best_cost = dp_cost;
                            choices_u32 = dp_choices;
                        }
                    }
                }
            }
        }

        if ambig_cids.is_empty() || diag.exact_bag_dp_used {
            let _ = best_cost;
            let res = Self::emit_reachable_result(&csr, &choices_u32, &mut scratch, fallback_res);
            return (res, diag);
        }

        if let Some((bnb_choices, bnb_cost)) =
            Self::try_exact_coupled_hub_cover_bnb(&csr, &choices_u32, best_cost, &mut scratch)
        {
            diag.exact_hub_bnb_used = true;
            diag.k_tuple_improvements += 1;
            choices_u32 = bnb_choices;
            let _ = bnb_cost;
            let res = Self::emit_reachable_result(&csr, &choices_u32, &mut scratch, fallback_res);
            return (res, diag);
        }

        let bu_bounds = Self::reachable_bottom_up_bounds(&csr);

        let mut hub_raw: FxHashMap<u32, FxHashMap<u32, Vec<(f64, f64, u32)>>> =
            FxHashMap::default();
        for &cid in &ambig_cids {
            for nid in csr.class_nodes(cid) {
                let hubs = Self::deterministic_cone_hubs(&csr, nid, cid, DEFAULT_MAX_CONE_HOPS);
                for hub in hubs {
                    let res_c =
                        Self::candidate_cone_residual_cost(&csr, &bu_bounds, cid, hub, nid);
                    hub_raw
                        .entry(hub)
                        .or_default()
                        .entry(cid)
                        .or_default()
                        .push((res_c, csr.node_cost[nid as usize], nid));
                }
            }
        }

        let mut multi_parent_hubs: Vec<(u32, Vec<(u32, Vec<u32>)>)> = hub_raw
            .into_iter()
            .filter(|(_, cmap)| cmap.len() >= 2)
            .map(|(hub, cmap)| {
                let mut pairs: Vec<(u32, Vec<u32>)> = cmap
                    .into_iter()
                    .map(|(cid, mut ranked)| {
                        ranked.sort_by(|a, b| {
                            a.0.total_cmp(&b.0)
                                .then_with(|| a.1.total_cmp(&b.1))
                                .then_with(|| {
                                    csr.node_ids[a.2 as usize].cmp(&csr.node_ids[b.2 as usize])
                                })
                        });
                        let top_nids: Vec<u32> = ranked
                            .into_iter()
                            .take(DEFAULT_MAX_CANDS_PER_HUB_CONSUMER)
                            .map(|(_, _, n)| n)
                            .collect();
                        (cid, top_nids)
                    })
                    .collect();
                pairs.sort_by_key(|a| a.0);
                (hub, pairs)
            })
            .collect();
        multi_parent_hubs.sort_by(|a, b| {
            csr.min_class_cost[b.0 as usize]
                .total_cmp(&csr.min_class_cost[a.0 as usize])
                .then_with(|| a.0.cmp(&b.0))
        });

        let mut reachable_mask = vec![false; num_classes];

        for _round in 0..DEFAULT_MAX_ROUNDS {
            let mut improved = false;
            if Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch).is_none() {
                break;
            }
            reachable_mask.fill(false);
            for &c in &scratch.postorder {
                reachable_mask[c as usize] = true;
            }

            for &cid in &ambig_cids {
                if !reachable_mask[cid as usize] {
                    continue;
                }
                let base_cost = Self::prepare_sink_residual(&csr, &choices_u32, cid, &mut scratch);
                let ep = scratch.epoch;
                let mut class_improved = false;

                for nid in csr.class_nodes(cid) {
                    if choices_u32[cid as usize] == nid {
                        continue;
                    }
                    let w_nid = csr.node_cost[nid as usize];
                    if csr.all_nonneg && base_cost + w_nid + EPSILON_ALLOWANCE >= best_cost {
                        continue;
                    }

                    scratch.extra_roots.clear();
                    let mut cyclic = false;
                    let mut lb_extra = 0.0_f64;
                    for &ch in csr.children(nid) {
                        if scratch.can_reach_c_epoch[ch as usize] == ep {
                            cyclic = true;
                            break;
                        }
                        if scratch.in_base_epoch[ch as usize] != ep {
                            scratch.extra_roots.push(ch);
                            if csr.all_nonneg {
                                lb_extra += csr.min_class_cost[ch as usize];
                            }
                        }
                    }
                    if cyclic {
                        continue;
                    }
                    if csr.all_nonneg
                        && base_cost + w_nid + lb_extra + EPSILON_ALLOWANCE >= best_cost
                    {
                        continue;
                    }

                    let cand_opt = if scratch.extra_roots.is_empty() {
                        Some(base_cost + w_nid)
                    } else {
                        Self::evaluate_incremental_extra(
                            &csr,
                            &choices_u32,
                            base_cost + w_nid,
                            best_cost,
                            &mut scratch,
                        )
                    };

                    if let Some(cand_cost) = cand_opt {
                        if Self::strictly_improves_f64(cand_cost, best_cost) {
                            best_cost = cand_cost;
                            choices_u32[cid as usize] = nid;
                            class_improved = true;
                            improved = true;
                        }
                    }
                }

                if class_improved {
                    if Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch).is_some() {
                        reachable_mask.fill(false);
                        for &c in &scratch.postorder {
                            reachable_mask[c as usize] = true;
                        }
                    }
                }
            }

            let mut k_windows_run = 0usize;
            for (_hub, pairs) in &multi_parent_hubs {
                let active: Vec<&(u32, Vec<u32>)> = pairs
                    .iter()
                    .filter(|(cid, nids)| reachable_mask[*cid as usize] && !nids.is_empty())
                    .collect();
                if active.len() < 2 {
                    continue;
                }

                let any_diff = active
                    .iter()
                    .any(|(cid, nids)| choices_u32[*cid as usize] != nids[0]);
                if any_diff {
                    let mut backup: Vec<(u32, u32)> = Vec::with_capacity(active.len());
                    for (cid, nids) in &active {
                        backup.push((*cid, choices_u32[*cid as usize]));
                        choices_u32[*cid as usize] = nids[0];
                    }
                    let mut accepted = false;
                    match Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch) {
                        Some(cand_cost) if Self::strictly_improves_f64(cand_cost, best_cost) => {
                            best_cost = cand_cost;
                            reachable_mask.fill(false);
                            for &c in &scratch.postorder {
                                reachable_mask[c as usize] = true;
                            }
                            if active.len() >= 4 {
                                diag.k_tuple_improvements += 1;
                            }
                            improved = true;
                            accepted = true;
                        }
                        None => {
                            for &(f_cid, ref f_nids) in &active {
                                if f_nids.len() < 2 {
                                    continue;
                                }
                                choices_u32[*f_cid as usize] = f_nids[1];
                                if let Some(alt_cost) =
                                    Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch)
                                {
                                    if Self::strictly_improves_f64(alt_cost, best_cost) {
                                        best_cost = alt_cost;
                                        reachable_mask.fill(false);
                                        for &c in &scratch.postorder {
                                            reachable_mask[c as usize] = true;
                                        }
                                        if active.len() >= 4 {
                                            diag.k_tuple_improvements += 1;
                                        }
                                        improved = true;
                                        accepted = true;
                                        break;
                                    }
                                }
                                choices_u32[*f_cid as usize] = f_nids[0];
                            }
                        }
                        _ => {}
                    }
                    if accepted {
                        continue;
                    }
                    for (cid, old) in backup {
                        choices_u32[cid as usize] = old;
                    }
                }

                if active.len() >= 4 && k_windows_run < MAX_K_WINDOWS {
                    k_windows_run += 1;
                    let win_k = active.len().min(MAX_K_TUPLE);
                    let mut opts: Vec<(u32, [u32; 2])> = Vec::with_capacity(win_k);
                    let mut nontrivial = 0usize;
                    for &item in &active[..win_k] {
                        let cid = item.0;
                        let nids = &item.1;
                        let cur_n = choices_u32[cid as usize];
                        let alt_n = if nids[0] != cur_n {
                            nids[0]
                        } else if nids.len() > 1 {
                            nids[1]
                        } else {
                            cur_n
                        };
                        if alt_n != cur_n {
                            nontrivial += 1;
                        }
                        opts.push((cid, [cur_n, alt_n]));
                    }
                    if nontrivial >= 4 {
                        let backup: Vec<(u32, u32)> =
                            opts.iter().map(|&(c, pair)| (c, pair[0])).collect();
                        let mut best_mask = 0usize;
                        for mask in 1usize..(1usize << win_k) {
                            if mask.count_ones() < 3 {
                                continue;
                            }
                            for b in 0..win_k {
                                let pick = (mask >> b) & 1;
                                choices_u32[opts[b].0 as usize] = opts[b].1[pick];
                            }
                            if let Some(cand_cost) =
                                Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch)
                            {
                                if Self::strictly_improves_f64(cand_cost, best_cost) {
                                    best_cost = cand_cost;
                                    best_mask = mask;
                                }
                            }
                        }
                        if best_mask != 0 {
                            for b in 0..win_k {
                                let pick = (best_mask >> b) & 1;
                                choices_u32[opts[b].0 as usize] = opts[b].1[pick];
                            }
                            let _ = Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch);
                            reachable_mask.fill(false);
                            for &c in &scratch.postorder {
                                reachable_mask[c as usize] = true;
                            }
                            diag.k_tuple_improvements += 1;
                            improved = true;
                            continue;
                        } else {
                            for (c, old) in backup {
                                choices_u32[c as usize] = old;
                            }
                        }
                    }
                }

                if active.len() >= 2 && active.len() <= DEFAULT_MAX_PAIRWISE_FANIN {
                    for i in 0..active.len() {
                        for j in (i + 1)..active.len() {
                            let (u_cid, u_nids) = active[i];
                            let (v_cid, v_nids) = active[j];
                            let mut pair_improved = false;
                            for &u_nid in u_nids {
                                for &v_nid in v_nids {
                                    if choices_u32[*u_cid as usize] == u_nid
                                        && choices_u32[*v_cid as usize] == v_nid
                                    {
                                        continue;
                                    }
                                    let old_u = choices_u32[*u_cid as usize];
                                    let old_v = choices_u32[*v_cid as usize];
                                    choices_u32[*u_cid as usize] = u_nid;
                                    choices_u32[*v_cid as usize] = v_nid;
                                    if let Some(cand_cost) =
                                        Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch)
                                    {
                                        if Self::strictly_improves_f64(cand_cost, best_cost) {
                                            best_cost = cand_cost;
                                            reachable_mask.fill(false);
                                            for &c in &scratch.postorder {
                                                reachable_mask[c as usize] = true;
                                            }
                                            improved = true;
                                            pair_improved = true;
                                            break;
                                        }
                                    }
                                    choices_u32[*u_cid as usize] = old_u;
                                    choices_u32[*v_cid as usize] = old_v;
                                }
                                if pair_improved {
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            if !improved {
                break;
            }
        }

        let res = Self::emit_reachable_result(&csr, &choices_u32, &mut scratch, fallback_res);
        (res, diag)
    }
}

impl Extractor for Tw4DpCoupledDagExtractor {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        self.extract_with_diagnostics(egraph, roots, false).0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extract::faster_greedy_dag_coupled_postpass::FasterGreedyDagCoupledPostPassExtractor;

    #[test]
    fn k4_coupled_diamond_beats_greedy_and_1opt_2opt_3opt() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub4", "children": [], "eclass": "H", "cost": 33.0},
                "C1.0": {"op": "c1_solo", "children": [], "eclass": "C1", "cost": 10.0},
                "C1.1": {"op": "c1_sh", "children": ["H.0"], "eclass": "C1", "cost": 1.0},
                "C2.0": {"op": "c2_solo", "children": [], "eclass": "C2", "cost": 10.0},
                "C2.1": {"op": "c2_sh", "children": ["H.0"], "eclass": "C2", "cost": 1.0},
                "C3.0": {"op": "c3_solo", "children": [], "eclass": "C3", "cost": 10.0},
                "C3.1": {"op": "c3_sh", "children": ["H.0"], "eclass": "C3", "cost": 1.0},
                "C4.0": {"op": "c4_solo", "children": [], "eclass": "C4", "cost": 10.0},
                "C4.1": {"op": "c4_sh", "children": ["H.0"], "eclass": "C4", "cost": 1.0},
                "C5.0": {"op": "c5_solo", "children": [], "eclass": "C5", "cost": 5.0},
                "C5.1": {"op": "c5_cyc", "children": ["H.0", "R.0"], "eclass": "C5", "cost": 0.0},
                "R.0": {"op": "root", "children": ["C1.0", "C2.0", "C3.0", "C4.0", "C5.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let fg = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post_v68 =
            FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        let (tw4_res, diag) =
            Tw4DpCoupledDagExtractor.extract_with_diagnostics(&egraph, &egraph.root_eclasses, true);
        tw4_res.check(&egraph);
        let fg_dag = fg.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post_v68.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let tw4_dag = tw4_res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((fg_dag - 46.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 46.0).abs() < EPSILON_ALLOWANCE);
        assert!((tw4_dag - 43.0).abs() < EPSILON_ALLOWANCE);
        assert!(diag.exact_bag_dp_used);
    }

    #[test]
    fn tw4_k5_clique_separator_nice_bag_dp_exact_acyclic() {
        let json = r#"{
            "nodes": {
                "H1.0": {"op": "h1_leaf", "children": [], "eclass": "H1", "cost": 6.0},
                "H1.1": {"op": "h1_cyc", "children": ["H2.0", "H3.0", "H4.0", "R.0"], "eclass": "H1", "cost": 0.0},
                "H2.0": {"op": "h2_dep", "children": ["H1.0"], "eclass": "H2", "cost": 5.0},
                "H2.1": {"op": "h2_cyc", "children": ["H3.0", "H4.0", "R.0"], "eclass": "H2", "cost": 0.0},
                "H3.0": {"op": "h3_dep", "children": ["H1.0", "H2.0"], "eclass": "H3", "cost": 4.0},
                "H3.1": {"op": "h3_cyc", "children": ["H4.0", "R.0"], "eclass": "H3", "cost": 0.0},
                "H4.0": {"op": "h4_dep", "children": ["H1.0", "H2.0", "H3.0"], "eclass": "H4", "cost": 3.0},
                "H4.1": {"op": "h4_cyc", "children": ["H1.0", "R.0"], "eclass": "H4", "cost": 0.0},
                "R.0": {"op": "r_expensive", "children": [], "eclass": "R", "cost": 25.0},
                "R.1": {"op": "r_shared_k4", "children": ["H1.0", "H2.0", "H3.0", "H4.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let (res, diag) =
            Tw4DpCoupledDagExtractor.extract_with_diagnostics(&egraph, &egraph.root_eclasses, true);
        res.check(&egraph);
        assert_eq!(diag.raw_treewidth, 4);
        assert_eq!(diag.raw_max_bag, 5);
        assert!(diag.exact_bag_dp_used);
        let dag = res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((dag - 19.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn high_tw_stage4c_k4_window_tuple_dp_escapes_3opt_and_cyclic_5th() {
        let mut nodes = serde_json::Map::new();
        nodes.insert(
            "H.0".into(),
            serde_json::json!({"op": "hub4", "children": [], "eclass": "H", "cost": 33.0}),
        );
        let mut root_chs = vec!["C1.0", "C2.0", "C3.0", "C4.0", "C5.0"];
        for idx in 1..=4 {
            let ci = format!("C{idx}");
            let s0 = format!("C{idx}.0");
            let s1 = format!("C{idx}.1");
            nodes.insert(
                s0,
                serde_json::json!({"op": "solo", "children": [], "eclass": ci, "cost": 10.0}),
            );
            nodes.insert(
                s1,
                serde_json::json!({"op": "sh", "children": ["H.0"], "eclass": ci, "cost": 1.0}),
            );
        }
        nodes.insert(
            "C5.0".into(),
            serde_json::json!({"op": "c5_solo", "children": [], "eclass": "C5", "cost": 5.0}),
        );
        nodes.insert(
            "C5.1".into(),
            serde_json::json!({"op": "c5_cyc", "children": ["H.0", "R.0"], "eclass": "C5", "cost": 0.0}),
        );
        let mut dummy_names = Vec::new();
        for d in 0..42 {
            let cid = format!("D{d}");
            let nid = format!("D{d}.0");
            nodes.insert(
                nid.clone(),
                serde_json::json!({"op": "pad", "children": [], "eclass": cid, "cost": 0.0}),
            );
            dummy_names.push(nid);
        }
        for dn in &dummy_names {
            root_chs.push(dn.as_str());
        }
        nodes.insert(
            "R.0".into(),
            serde_json::json!({"op": "root", "children": root_chs, "eclass": "R", "cost": 1.0}),
        );
        let top = serde_json::json!({"nodes": nodes, "root_eclasses": ["R"]});
        let egraph: EGraph = serde_json::from_value(top).expect("valid egraph");
        let post_v68 =
            FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        let (tw4_res, diag) = Tw4DpCoupledDagExtractor.extract_with_diagnostics(
            &egraph,
            &egraph.root_eclasses,
            false,
        );
        tw4_res.check(&egraph);
        let post_dag = post_v68.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let tw4_dag = tw4_res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((post_dag - 46.0).abs() < EPSILON_ALLOWANCE);
        assert!((tw4_dag - 43.0).abs() < EPSILON_ALLOWANCE);
        assert!(!diag.exact_bag_dp_used);
        assert!(diag.k_tuple_improvements >= 1);
    }

    #[test]
    fn dangling_root_safe_and_dual_seed_envelope() {
        let json = r#"{
            "nodes": {
                "R.0": {"op": "leaf", "children": [], "eclass": "R", "cost": 4.0},
                "DEAD.0": {"op": "dead", "children": [], "eclass": "DEAD", "cost": 500.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let roots = vec![ClassId::from("R"), ClassId::from("NONEXISTENT_ROOT")];
        let cone = Tw4DpCoupledDagExtractor::reachable_cone_from_roots(&egraph, &roots);
        assert_eq!(cone.len(), 1);
        assert!(cone.contains(&ClassId::from("R")));
        let res = Tw4DpCoupledDagExtractor.extract(&egraph, &roots);
        assert!(res.choices.contains_key(&ClassId::from("R")));
    }
}
