"""Linear O(L) token-indexed denominator positivity & zero classifier with cumulative budget.

Outcomes:
- DenomVerdict.NONZERO: provably strictly positive / nonzero (positive literal,
  positive sum, product of nonzeros, positive Nat base^nonneg, Nat.succ,
  or unshadowed nonzero/positive hypothesis).
- DenomVerdict.ZERO: provably zero (literal 0, 0 * e, e * 0, n - n).
- DenomVerdict.UNKNOWN: fail-closed (aliases, unguarded vars, Int sums,
  Nat.sub, division-as-denominator, 0^0, shadowed vars, unknown calls,
  or exceeded per-expression / cumulative token budget).
"""

from __future__ import annotations

import contextlib
import contextvars
from enum import Enum
import re
from typing import Callable, Iterator, List, Optional, Set, Tuple


_UNICODE_IDENT_RE = re.compile(r"(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*\Z")
MAX_DENOM_EXPR_DEPTH: int = 512
MAX_DENOM_EXPR_TOKENS: int = 8_192
MAX_CUMULATIVE_DENOM_TOKENS: int = 32_768
MAX_CUMULATIVE_DENOM_CALLS: int = 4_096


class DenomVerdict(str, Enum):
    NONZERO = "NONZERO"
    ZERO = "ZERO"
    UNKNOWN = "UNKNOWN"


class DenomBudgetTracker:
    """Cumulative per-audit token and call budget preventing multi-declaration O(K*D) DoS."""

    __slots__ = ("max_tokens", "max_calls", "used_tokens", "used_calls", "exceeded")

    def __init__(
        self,
        max_tokens: int = MAX_CUMULATIVE_DENOM_TOKENS,
        max_calls: int = MAX_CUMULATIVE_DENOM_CALLS,
    ) -> None:
        self.max_tokens = max_tokens
        self.max_calls = max_calls
        self.used_tokens = 0
        self.used_calls = 0
        self.exceeded = False

    def charge(self, token_count: int) -> bool:
        self.used_calls += 1
        self.used_tokens += token_count
        if self.used_calls > self.max_calls or self.used_tokens > self.max_tokens:
            self.exceeded = True
            return False
        return True


_ACTIVE_DENOM_BUDGET: contextvars.ContextVar[Optional[DenomBudgetTracker]] = contextvars.ContextVar(
    "proofgate_active_denom_budget",
    default=None,
)


@contextlib.contextmanager
def denom_budget_scope(
    max_tokens: int = MAX_CUMULATIVE_DENOM_TOKENS,
    max_calls: int = MAX_CUMULATIVE_DENOM_CALLS,
) -> Iterator[DenomBudgetTracker]:
    """Install a fresh cumulative denominator token budget for one file audit."""
    tracker = DenomBudgetTracker(max_tokens=max_tokens, max_calls=max_calls)
    tok = _ACTIVE_DENOM_BUDGET.set(tracker)
    try:
        yield tracker
    finally:
        _ACTIVE_DENOM_BUDGET.reset(tok)


def get_active_denom_budget() -> Optional[DenomBudgetTracker]:
    return _ACTIVE_DENOM_BUDGET.get()


def strip_outer_parens(expr: str) -> str:
    """Linear O(L) outer-parenthesis stripper via single-pass bracket matching."""
    s = expr.strip()
    n = len(s)
    if n < 2 or s[0] != "(" or s[-1] != ")":
        return s
    stack: List[int] = []
    match_close: dict[int, int] = {}
    for idx, ch in enumerate(s):
        if ch == "(":
            stack.append(idx)
        elif ch == ")":
            if not stack:
                return s
            match_close[stack.pop()] = idx
    if stack:
        return s
    lo, hi = 0, n
    while lo < hi:
        while lo < hi and s[lo].isspace():
            lo += 1
        while hi > lo and s[hi - 1].isspace():
            hi -= 1
        if hi - lo >= 2 and s[lo] == "(" and match_close.get(lo, -1) == hi - 1:
            lo += 1
            hi -= 1
        else:
            break
    return s[lo:hi].strip()


def strip_type_annot_and_parens(expr: str) -> str:
    s = strip_outer_parens(expr)
    depth = 0
    for i, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and (i + 1 >= len(s) or s[i + 1] != "="):
            s = s[:i].strip()
            break
    return strip_outer_parens(s)


def split_top_level_op(expr: str, op: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and expr[i : i + len(op)] == op:
            prev_c = expr[i - 1] if i > 0 else " "
            next_c = expr[i + len(op)] if i + len(op) < n else " "
            if op == "-" and (next_c == ">" or prev_c in "<=>:-" or next_c == "-"):
                i += 1
                continue
            if op == "/" and (prev_c in "/-\\" or next_c in "/-=\\"):
                i += 1
                continue
            parts.append(expr[start:i].strip())
            start = i + len(op)
            i += len(op)
            continue
        i += 1
    parts.append(expr[start:].strip())
    return parts


_DENOM_TOK_RE = re.compile(
    r"""(?x)
    (?P<NAT_SUB>\bNat\.sub\b)
    | (?P<NAT_DIV>\bNat\.div\b)
    | (?P<NAT_MOD>\bNat\.mod\b)
    | (?P<NAT_SUCC>\bNat\.succ\b)
    | (?P<DOT_SUCC>\.succ\b)
    | (?P<COMPOUND>->|:=|<=|>=|<-|/\\|\\/|/-|-/|/=|--|[\u2192\u2190\u2264\u2265\u2260])
    | (?P<LPAREN>\()
    | (?P<RPAREN>\))
    | (?P<LBRACK>[\[\{\u2983\u27e8])
    | (?P<RBRACK>[\]\}\u2984\u27e9])
    | (?P<COLON>:)
    | (?P<PLUS>\+)
    | (?P<MUL>\*)
    | (?P<POW>\^)
    | (?P<SUB>-)
    | (?P<DIV>/)
    | (?P<MOD>%)
    | (?P<POS_INT>(?<![\w.])[1-9]\d*(?![\w]|\.\d))
    | (?P<ZERO_INT>(?<![\w.])0+(?![\w]|\.\d))
    | (?P<IDENT>(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*)
    | (?P<OTHER>\S)
    """
)


class _BracketFrame:
    """Per-parenthesis-level operator index table built in one O(L) pass."""

    __slots__ = ("open_idx", "colon_idx", "sub_ops", "div_ops", "mod_ops", "plus_ops", "mul_ops", "pow_ops")

    def __init__(self, open_idx: int) -> None:
        self.open_idx = open_idx
        self.colon_idx = -1
        self.sub_ops: List[int] = []
        self.div_ops: List[int] = []
        self.mod_ops: List[int] = []
        self.plus_ops: List[int] = []
        self.mul_ops: List[int] = []
        self.pow_ops: List[int] = []


class _ParsedDenomExpr:
    """Tokenized denominator expression with O(1) paren stripping and frame-indexed operators."""

    __slots__ = (
        "raw",
        "kinds",
        "texts",
        "starts",
        "ends",
        "n",
        "valid_brackets",
        "max_depth",
        "match_close",
        "frames",
        "root_frame",
        "chain_start",
        "nat_sub_pfx",
        "nat_div_pfx",
        "nat_mod_pfx",
    )

    def __init__(self, raw: str) -> None:
        self.raw = raw
        kinds: List[str] = []
        texts: List[str] = []
        starts: List[int] = []
        ends: List[int] = []
        for m in _DENOM_TOK_RE.finditer(raw):
            kinds.append(m.lastgroup or "OTHER")
            texts.append(m.group(0))
            starts.append(m.start())
            ends.append(m.end())

        n = len(kinds)
        self.kinds = kinds
        self.texts = texts
        self.starts = starts
        self.ends = ends
        self.n = n
        self.match_close = [-1] * n
        self.frames: List[Optional[_BracketFrame]] = [None] * n
        root = _BracketFrame(-1)
        self.root_frame = root

        chain_start = [0] * n
        nat_sub_pfx = [0] * (n + 1)
        nat_div_pfx = [0] * (n + 1)
        nat_mod_pfx = [0] * (n + 1)

        stack: List[Tuple[str, _BracketFrame]] = [("", root)]
        valid = True
        max_d = 0
        open_to_close = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}

        for i in range(n):
            kd = kinds[i]
            tx = texts[i]
            chain_start[i] = chain_start[i - 1] if (i > 0 and starts[i] == ends[i - 1]) else i
            nat_sub_pfx[i + 1] = nat_sub_pfx[i] + (1 if kd == "NAT_SUB" else 0)
            nat_div_pfx[i + 1] = nat_div_pfx[i] + (1 if kd == "NAT_DIV" else 0)
            nat_mod_pfx[i + 1] = nat_mod_pfx[i] + (1 if kd == "NAT_MOD" else 0)

            if kd in ("LPAREN", "LBRACK"):
                fr = _BracketFrame(i)
                self.frames[i] = fr
                stack.append((open_to_close.get(tx, ")"), fr))
                cur_d = len(stack) - 1
                if cur_d > max_d:
                    max_d = cur_d
            elif kd in ("RPAREN", "RBRACK"):
                if len(stack) <= 1 or stack[-1][0] != tx:
                    valid = False
                else:
                    _, popped = stack.pop()
                    self.match_close[popped.open_idx] = i
            else:
                top_fr = stack[-1][1]
                if kd == "COLON":
                    if top_fr.colon_idx == -1:
                        top_fr.colon_idx = i
                elif kd == "SUB":
                    top_fr.sub_ops.append(i)
                elif kd == "DIV":
                    top_fr.div_ops.append(i)
                elif kd == "MOD":
                    top_fr.mod_ops.append(i)
                elif kd == "PLUS":
                    top_fr.plus_ops.append(i)
                elif kd == "MUL":
                    top_fr.mul_ops.append(i)
                elif kd == "POW":
                    top_fr.pow_ops.append(i)

        if len(stack) != 1:
            valid = False
        self.valid_brackets = valid
        self.max_depth = max_d
        self.chain_start = chain_start
        self.nat_sub_pfx = nat_sub_pfx
        self.nat_div_pfx = nat_div_pfx
        self.nat_mod_pfx = nat_mod_pfx

    def normalize_span(self, lo: int, hi: int, frame: _BracketFrame) -> Tuple[int, int, _BracketFrame, int]:
        """Strip outer parens and top-level ': Type' annotation in O(stripped layers), returning (lo, hi, frame, stripped_layers)."""
        kinds = self.kinds
        mc = self.match_close
        frames = self.frames
        layers = 0
        while lo < hi and kinds[lo] == "LPAREN" and mc[lo] == hi - 1:
            inner_fr = frames[lo]
            if inner_fr is None:
                break
            lo += 1
            hi -= 1
            frame = inner_fr
            layers += 1
        c_idx = frame.colon_idx
        if lo <= c_idx < hi:
            hi = c_idx
            while lo < hi and kinds[lo] == "LPAREN" and mc[lo] == hi - 1:
                inner_fr = frames[lo]
                if inner_fr is None:
                    break
                lo += 1
                hi -= 1
                frame = inner_fr
                layers += 1
        return lo, hi, frame, layers

    def has_any_bad_nat(self, lo: int, hi: int) -> bool:
        return (
            (self.nat_sub_pfx[hi] > self.nat_sub_pfx[lo])
            or (self.nat_div_pfx[hi] > self.nat_div_pfx[lo])
            or (self.nat_mod_pfx[hi] > self.nat_mod_pfx[lo])
        )


def _ops_in_range(ops: List[int], lo: int, hi: int) -> List[int]:
    if not ops or ops[-1] < lo or ops[0] >= hi:
        return []
    if ops[0] >= lo and ops[-1] < hi:
        return ops
    return [ idx for idx in ops if lo <= idx < hi ]


def _single_nat_succ_arg_valid(parsed: _ParsedDenomExpr, arg_lo: int, hi: int) -> bool:
    """Check in O(1) whether tokens[arg_lo:hi] form a single balanced argument to prefix Nat.succ."""
    if arg_lo >= hi:
        return False
    kinds = parsed.kinds
    while arg_lo < hi and kinds[arg_lo] == "NAT_SUCC":
        arg_lo += 1
    if arg_lo >= hi:
        return False
    if kinds[arg_lo] == "LPAREN":
        end_p = parsed.match_close[arg_lo]
        if end_p == hi - 1:
            return True
        if end_p != -1 and end_p + 1 < hi and parsed.chain_start[hi - 1] <= end_p + 1:
            # e.g. (n + 1).succ
            return all(kinds[k] == "DOT_SUCC" for k in range(end_p + 1, hi))
        return False
    # Unparenthesized atom or tight chain like n or n.succ or a^b
    if parsed.chain_start[hi - 1] <= arg_lo:
        return all(
            kinds[k] not in ("COLON", "COMPOUND", "OTHER")
            for k in range(arg_lo, hi)
        )
    # Check atom ^ atom (extract_balanced_arg allows whitespace around ^)
    for k in range(arg_lo + 1, hi - 1):
        if kinds[k] == "POW":
            left_ok = (kinds[arg_lo] == "LPAREN" and parsed.match_close[arg_lo] == k - 1) or (parsed.chain_start[k - 1] <= arg_lo)
            right_ok = (kinds[k + 1] == "LPAREN" and parsed.match_close[k + 1] == hi - 1) or (parsed.chain_start[hi - 1] <= k + 1)
            if left_ok and right_ok:
                return True
    return False


def _eval_nat_sign_linear(
    parsed: _ParsedDenomExpr,
    init_lo: int,
    init_hi: int,
    init_frame: _BracketFrame,
    nonzero_vars: Set[str],
    pos_vars: Set[str],
    nat_vars: Set[str],
    is_shadowed: Optional[Callable[[str], bool]],
    init_depth: int = 0,
) -> int:
    """Iterative O(L) Nat sign evaluator over _ParsedDenomExpr: 2=POS, 1=NONNEG, 0=OTHER."""
    if not parsed.valid_brackets or parsed.max_depth > MAX_DENOM_EXPR_DEPTH:
        return 0

    kinds = parsed.kinds
    texts = parsed.texts
    memo: dict[Tuple[int, int], int] = {}

    # Explicit post-order stack frames: (mode, key, op_kind, children_spans, depth)
    # mode 0 = enter span (lo, hi, frame, depth); mode 1 = combine children results
    work: List[Tuple[int, Tuple[int, int], str, List[Tuple[int, int, _BracketFrame]], int, Optional[_BracketFrame]]] = [
        (0, (init_lo, init_hi), "", [], init_depth, init_frame)
    ]

    while work:
        mode, span_key, op_kind, children, depth, fr_opt = work.pop()
        if mode == 1:
            if op_kind == "ADD":
                has_pos = False
                ok = True
                for clo, chi, _ in children:
                    st = memo.get((clo, chi), 0)
                    if st == 0:
                        ok = False
                        break
                    if st == 2:
                        has_pos = True
                memo[span_key] = (2 if has_pos else 1) if ok else 0
            elif op_kind == "MUL":
                all_pos = True
                ok = True
                for clo, chi, _ in children:
                    st = memo.get((clo, chi), 0)
                    if st == 0:
                        ok = False
                        break
                    if st < 2:
                        all_pos = False
                memo[span_key] = (2 if all_pos else 1) if ok else 0
            elif op_kind == "POW":
                b_lo, b_hi, _ = children[0]
                e_lo, e_hi, _ = children[1]
                b_st = memo.get((b_lo, b_hi), 0)
                e_st = memo.get((e_lo, e_hi), 0)
                if b_st == 0 or e_st == 0:
                    memo[span_key] = 0
                else:
                    memo[span_key] = 2 if b_st == 2 else 1
            elif op_kind == "DOT_SUCC":
                b_lo, b_hi, _ = children[0]
                b_st = memo.get((b_lo, b_hi), 0)
                memo[span_key] = 2 if b_st >= 1 else 0
            continue

        raw_lo, raw_hi = span_key
        if raw_Span := memo.get(span_key):
            continue
        if span_key in memo:
            continue
        if depth > MAX_DENOM_EXPR_DEPTH or fr_opt is None:
            memo[span_key] = 0
            continue

        lo, hi, fr, stripped = parsed.normalize_span(raw_lo, raw_hi, fr_opt)
        eff_depth = depth
        if eff_depth > MAX_DENOM_EXPR_DEPTH or lo >= hi:
            memo[span_key] = 0
            continue

        norm_key = (lo, hi)
        if norm_key in memo:
            memo[span_key] = memo[norm_key]
            continue

        # Single-token fast path
        if hi - lo == 1:
            kd = kinds[lo]
            tx = texts[lo]
            if kd == "POS_INT":
                res = 2
            elif kd == "ZERO_INT":
                res = 1
            elif kd == "IDENT":
                if is_shadowed is not None and is_shadowed(tx):
                    res = 0
                elif tx in pos_vars or (tx in nonzero_vars and tx in nat_vars):
                    res = 2
                elif tx in nat_vars:
                    res = 1
                else:
                    res = 0
            else:
                res = 0
            memo[norm_key] = res
            memo[span_key] = res
            continue

        # Forbidden operators or Nat.sub/div/mod anywhere in [lo, hi)
        if (
            _ops_in_range(fr.sub_ops, lo, hi)
            or _ops_in_range(fr.div_ops, lo, hi)
            or _ops_in_range(fr.mod_ops, lo, hi)
            or parsed.has_any_bad_nat(lo, hi)
        ):
            memo[norm_key] = 0
            memo[span_key] = 0
            continue

        # Top-level '+'
        plus_ops = _ops_in_range(fr.plus_ops, lo, hi)
        if plus_ops:
            ch_spans: List[Tuple[int, int, _BracketFrame]] = []
            cur = lo
            empty_part = False
            for op_i in plus_ops:
                if op_i <= cur:
                    empty_part = True
                    break
                ch_spans.append((cur, op_i, fr))
                cur = op_i + 1
            if empty_part or cur >= hi:
                memo[norm_key] = 0
                memo[span_key] = 0
                continue
            ch_spans.append((cur, hi, fr))
            work.append((1, span_key, "ADD", ch_spans, eff_depth, None))
            for clo, chi, cfr in reversed(ch_spans):
                work.append((0, (clo, chi), "", [], eff_depth + 1, cfr))
            continue

        # Top-level '*'
        mul_ops = _ops_in_range(fr.mul_ops, lo, hi)
        if mul_ops:
            ch_spans = []
            cur = lo
            empty_part = False
            for op_i in mul_ops:
                if op_i <= cur:
                    empty_part = True
                    break
                ch_spans.append((cur, op_i, fr))
                cur = op_i + 1
            if empty_part or cur >= hi:
                memo[norm_key] = 0
                memo[span_key] = 0
                continue
            ch_spans.append((cur, hi, fr))
            work.append((1, span_key, "MUL", ch_spans, eff_depth, None))
            for clo, chi, cfr in reversed(ch_spans):
                work.append((0, (clo, chi), "", [], eff_depth + 1, cfr))
            continue

        # Top-level '^' (binary only; chained unparenthesized a ^ b ^ c fails closed)
        pow_ops = _ops_in_range(fr.pow_ops, lo, hi)
        if pow_ops:
            if len(pow_ops) != 1 or pow_ops[0] <= lo or pow_ops[0] + 1 >= hi:
                memo[norm_key] = 0
                memo[span_key] = 0
                continue
            p_i = pow_ops[0]
            ch_spans = [(lo, p_i, fr), (p_i + 1, hi, fr)]
            work.append((1, span_key, "POW", ch_spans, eff_depth, None))
            work.append((0, (p_i + 1, hi), "", [], eff_depth + 1, fr))
            work.append((0, (lo, p_i), "", [], eff_depth + 1, fr))
            continue

        # Prefix Nat.succ <arg>
        if kinds[lo] == "NAT_SUCC" and parsed.starts[lo + 1] > parsed.ends[lo]:
            if is_shadowed is not None and (is_shadowed("Nat.succ") or is_shadowed("succ")):
                res = 0
            else:
                res = 2 if _single_nat_succ_arg_valid(parsed, lo + 1, hi) else 0
            memo[norm_key] = res
            memo[span_key] = res
            continue

        # Postfix <base>.succ
        if kinds[hi - 1] == "DOT_SUCC" and hi - 1 > lo and parsed.starts[hi - 1] == parsed.ends[hi - 2]:
            if is_shadowed is not None and (is_shadowed("Nat.succ") or is_shadowed("succ")):
                memo[norm_key] = 0
                memo[span_key] = 0
                continue
            base_is_paren = kinds[lo] == "LPAREN" and parsed.match_close[lo] == hi - 2
            base_is_tight = parsed.chain_start[hi - 2] <= lo
            if base_is_paren or base_is_tight:
                ch_spans = [(lo, hi - 1, fr)]
                work.append((1, span_key, "DOT_SUCC", ch_spans, eff_depth, None))
                work.append((0, (lo, hi - 1), "", [], eff_depth + 1, fr))
                continue

        memo[norm_key] = 0
        memo[span_key] = 0

    return memo.get((init_lo, init_hi), 0)


def _parse_and_charge_budget(
    expr: str,
    budget_tracker: Optional[DenomBudgetTracker] = None,
) -> Optional[_ParsedDenomExpr]:
    s = strip_outer_parens(expr)
    if not s:
        return None
    parsed = _ParsedDenomExpr(s)
    if parsed.n == 0 or not parsed.valid_brackets or parsed.max_depth > MAX_DENOM_EXPR_DEPTH or parsed.n > MAX_DENOM_EXPR_TOKENS:
        if budget_tracker is not None:
            budget_tracker.charge(parsed.n)
        else:
            active = _ACTIVE_DENOM_BUDGET.get()
            if active is not None:
                active.charge(parsed.n)
        return None
    tracker = budget_tracker if budget_tracker is not None else _ACTIVE_DENOM_BUDGET.get()
    if tracker is not None and not tracker.charge(parsed.n):
        return None
    return parsed


def _classify_nat_sign_memo(
    expr: str,
    nonzero_vars: Set[str],
    pos_vars: Set[str],
    nat_vars: Set[str],
    is_shadowed: Optional[Callable[[str], bool]] = None,
    _memo: Optional[dict[str, int]] = None,
    _depth: int = 0,
    *,
    _parsed: Optional[_ParsedDenomExpr] = None,
    budget_tracker: Optional[DenomBudgetTracker] = None,
) -> int:
    """Linear O(L) token-indexed Nat sign classifier: 2=POS, 1=NONNEG, 0=OTHER."""
    if _depth > MAX_DENOM_EXPR_DEPTH:
        return 0
    parsed = _parsed if _parsed is not None else _parse_and_charge_budget(expr, budget_tracker=budget_tracker)
    if parsed is None:
        return 0
    return _eval_nat_sign_linear(
        parsed,
        0,
        parsed.n,
        parsed.root_frame,
        nonzero_vars,
        pos_vars,
        nat_vars,
        is_shadowed,
        init_depth=_depth,
    )


def _is_structurally_nonneg_nat(
    expr: str,
    nat_vars: Set[str],
    pos_vars: Set[str],
    is_shadowed: Optional[Callable[[str], bool]] = None,
    *,
    _parsed: Optional[_ParsedDenomExpr] = None,
    budget_tracker: Optional[DenomBudgetTracker] = None,
) -> bool:
    return (
        _classify_nat_sign_memo(
            expr,
            set(),
            pos_vars,
            nat_vars,
            is_shadowed,
            _parsed=_parsed,
            budget_tracker=budget_tracker,
        )
        >= 1
    )


def _is_structurally_positive_nat(
    expr: str,
    nonzero_vars: Set[str],
    pos_vars: Set[str],
    nat_vars: Set[str],
    is_shadowed: Optional[Callable[[str], bool]] = None,
    *,
    _parsed: Optional[_ParsedDenomExpr] = None,
    budget_tracker: Optional[DenomBudgetTracker] = None,
) -> bool:
    return (
        _classify_nat_sign_memo(
            expr,
            nonzero_vars,
            pos_vars,
            nat_vars,
            is_shadowed,
            _parsed=_parsed,
            budget_tracker=budget_tracker,
        )
        == 2
    )


def _classify_denom_span(
    parsed: _ParsedDenomExpr,
    raw_lo: int,
    raw_hi: int,
    raw_fr: _BracketFrame,
    nonzero_vars: Set[str],
    pos_vars: Set[str],
    nat_vars: Set[str],
    is_shadowed: Optional[Callable[[str], bool]],
    depth: int,
) -> DenomVerdict:
    if depth > MAX_DENOM_EXPR_DEPTH:
        return DenomVerdict.UNKNOWN
    lo, hi, fr, stripped = parsed.normalize_span(raw_lo, raw_hi, raw_fr)
    eff_depth = depth
    if eff_depth > MAX_DENOM_EXPR_DEPTH or lo >= hi:
        return DenomVerdict.UNKNOWN

    kinds = parsed.kinds
    texts = parsed.texts
    if hi - lo == 1:
        kd = kinds[lo]
        tx = texts[lo]
        if kd == "ZERO_INT":
            return DenomVerdict.ZERO
        if kd == "POS_INT":
            return DenomVerdict.NONZERO
        if kd == "IDENT":
            if is_shadowed is not None and is_shadowed(tx):
                return DenomVerdict.UNKNOWN
            if tx in nonzero_vars or tx in pos_vars:
                return DenomVerdict.NONZERO
            return DenomVerdict.UNKNOWN
        return DenomVerdict.UNKNOWN

    # Top-level subtraction: provably zero n - n vs unknown subtraction
    sub_ops = _ops_in_range(fr.sub_ops, lo, hi)
    if len(sub_ops) == 1:
        mid = sub_ops[0]
        if mid > lo and mid + 1 < hi:
            lhs_s = parsed.raw[parsed.starts[lo] : parsed.ends[mid - 1]].strip()
            rhs_s = parsed.raw[parsed.starts[mid + 1] : parsed.ends[hi - 1]].strip()
            if lhs_s and lhs_s == rhs_s:
                return DenomVerdict.ZERO
        return DenomVerdict.UNKNOWN
    if len(sub_ops) > 1 or (parsed.nat_sub_pfx[hi] > parsed.nat_sub_pfx[lo]):
        return DenomVerdict.UNKNOWN

    if _ops_in_range(fr.div_ops, lo, hi) or (parsed.nat_div_pfx[hi] > parsed.nat_div_pfx[lo]):
        return DenomVerdict.UNKNOWN
    if _ops_in_range(fr.mod_ops, lo, hi) or (parsed.nat_mod_pfx[hi] > parsed.nat_mod_pfx[lo]):
        return DenomVerdict.UNKNOWN

    plus_ops = _ops_in_range(fr.plus_ops, lo, hi)
    if not plus_ops:
        mul_ops = _ops_in_range(fr.mul_ops, lo, hi)
        if mul_ops:
            cur = lo
            sub_verdicts: List[DenomVerdict] = []
            for op_i in mul_ops:
                if op_i <= cur:
                    return DenomVerdict.UNKNOWN
                sub_verdicts.append(
                    _classify_denom_span(
                        parsed,
                        cur,
                        op_i,
                        fr,
                        nonzero_vars,
                        pos_vars,
                        nat_vars,
                        is_shadowed,
                        eff_depth + 1,
                    )
                )
                cur = op_i + 1
            if cur >= hi:
                return DenomVerdict.UNKNOWN
            sub_verdicts.append(
                _classify_denom_span(
                    parsed,
                    cur,
                    hi,
                    fr,
                    nonzero_vars,
                    pos_vars,
                    nat_vars,
                    is_shadowed,
                    eff_depth + 1,
                )
            )
            if any(v == DenomVerdict.ZERO for v in sub_verdicts):
                return DenomVerdict.ZERO
            if all(v == DenomVerdict.NONZERO for v in sub_verdicts):
                return DenomVerdict.NONZERO
            if _eval_nat_sign_linear(parsed, lo, hi, fr, nonzero_vars, pos_vars, nat_vars, is_shadowed, eff_depth) == 2:
                return DenomVerdict.NONZERO
            return DenomVerdict.UNKNOWN

    # Delegate to _is_structurally_positive_nat on top-level span (reusing pre-tokenized _ParsedDenomExpr)
    if lo == 0 and hi == parsed.n:
        if _is_structurally_positive_nat(
            parsed.raw,
            nonzero_vars,
            pos_vars,
            nat_vars,
            is_shadowed,
            _parsed=parsed,
        ):
            return DenomVerdict.NONZERO
    else:
        if _eval_nat_sign_linear(parsed, lo, hi, fr, nonzero_vars, pos_vars, nat_vars, is_shadowed, eff_depth) == 2:
            return DenomVerdict.NONZERO
    return DenomVerdict.UNKNOWN


def classify_denominator(
    expr: str,
    *,
    nonzero_vars: Set[str],
    pos_vars: Set[str],
    nat_vars: Set[str],
    is_shadowed: Optional[Callable[[str], bool]] = None,
    _depth: int = 0,
    budget_tracker: Optional[DenomBudgetTracker] = None,
) -> DenomVerdict:
    """Three-valued fail-closed linear O(L) denominator classifier: NONZERO | ZERO | UNKNOWN."""
    if _depth > MAX_DENOM_EXPR_DEPTH:
        return DenomVerdict.UNKNOWN
    parsed = _parse_and_charge_budget(expr, budget_tracker=budget_tracker)
    if parsed is None:
        return DenomVerdict.UNKNOWN
    return _classify_denom_span(
        parsed,
        0,
        parsed.n,
        parsed.root_frame,
        nonzero_vars,
        pos_vars,
        nat_vars,
        is_shadowed,
        _depth,
    )


def extract_balanced_arg(text: str, pos: int) -> Tuple[str, int]:
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if pos >= n:
        return "", pos
    if text[pos] == "(":
        depth = 0
        start = pos
        i = pos
        while i < n:
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
                if depth == 0:
                    j = i + 1
                    while text[j : j + 5] == ".succ" and (j + 5 >= n or not (text[j + 5].isalnum() or text[j + 5] in "_'")):
                        j += 5
                    return text[start:j].strip(), j
            i += 1
        return text[start:].strip(), n
    start = pos
    i = pos
    depth = 0
    while i < n:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            if depth == 0:
                break
            depth -= 1
        elif depth == 0:
            if ch in "+-*/%,=<>≠≤≥:;":
                break
            if text[i : i + 2] in (":=", "->"):
                break
            if ch.isspace():
                rest = text[i:].lstrip()
                if not rest:
                    break
                if rest[0] == "^":
                    i += 1
                    continue
                if text[start:i].strip() == "Nat.succ":
                    i += 1
                    continue
                if rest.startswith(("+", "-", "*", "/", "%", "=", "<", ">", "≠", "≤", "≥", ":=", "->", "by", ",", ")", "]", "}")):
                    break
                if text[start:i].rstrip().endswith("^"):
                    i += 1
                    continue
                break
        i += 1
    return text[start:i].strip(), i


def extract_nat_div_denominators(text: str) -> List[Tuple[int, str]]:
    """Extract (offset, denom_expr) pairs for prefix Nat.div applications."""
    out: List[Tuple[int, str]] = []
    for m in re.finditer(r"\b(?:Nat\.(?:div|mod)|HDiv\.hDiv|Div\.div|HMod\.hMod|Mod\.mod)\b", text):
        _, after_num = extract_balanced_arg(text, m.end())
        denom, _ = extract_balanced_arg(text, after_num)
        if denom:
            out.append((m.start(), denom))
    return out


def extract_division_denominators(text: str) -> List[Tuple[int, str]]:
    """Extract (offset, denom_expr) pairs for infix / and prefix Nat.div."""
    out: List[Tuple[int, str]] = []
    n = len(text)
    i = 0
    while i < n:
        if text[i] == "/":
            prev_c = text[i - 1] if i > 0 else " "
            next_c = text[i + 1] if i + 1 < n else " "
            if prev_c not in "/-\\" and next_c not in "/-=\\":
                denom, _ = extract_balanced_arg(text, i + 1)
                if denom:
                    out.append((i, denom))
        i += 1
    out.extend(extract_nat_div_denominators(text))
    return out
