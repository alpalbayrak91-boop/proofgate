import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas

namespace OeisA113010Audit256

open Nat

/-- Canonical definition from FormalConjectures/OEIS/113010.lean. -/
def a (n : ℕ) : ℕ :=
  ((10).digits n).length ^ (List.sum ((10).digits n))

/-- Mathematical 1-digit-zero convention (as used in sibling 113019.lean). -/
def aMath (n : ℕ) : ℕ :=
  ((10).digits (max 1 n)).length ^ (List.sum ((10).digits n))

theorem a_0 : a 0 = 1 := by decide
theorem a_1 : a 1 = 1 := by decide
theorem a_2 : a 2 = 1 := by decide
theorem a_3 : a 3 = 1 := by decide
theorem a_4 : a 4 = 1 := by decide
theorem a_32 : a 32 = 32 := by decide

/-- Zero misformalization at n = 0; 0^0 = 1 and 1^0 = 1 coincide for all n. -/
theorem a_eq_aMath (n : ℕ) : a n = aMath n := by
  cases n with
  | zero => decide
  | succ m => simp [a, aMath]

/-- n = 0 is not a fixed point, so PR #5522 dropping n > 0 is sound. -/
theorem fixed_point_pos {n : ℕ} (h : a n = n) : 0 < n := by
  cases n with
  | zero =>
    have h0 : a 0 = 1 := a_0
    omega
  | succ m => exact Nat.succ_pos m

/-- Universal log-sandwich necessary conditions for any fixed point a n = n. -/
theorem fixed_point_log_sandwich {n : ℕ} (h : a n = n) :
    1 ≤ ((10).digits n).length ∧
    10 ^ (((10).digits n).length - 1) ≤ ((10).digits n).length ^ List.sum ((10).digits n) ∧
    ((10).digits n).length ^ List.sum ((10).digits n) < 10 ^ ((10).digits n).length := by
  have hpos : 0 < n := fixed_point_pos h
  have hne : n ≠ 0 := Nat.ne_of_gt hpos
  have hb : 1 < (10 : ℕ) := by decide
  have hd_ne : (10).digits n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hd_pos : 1 ≤ ((10).digits n).length := List.length_pos_iff.mpr hd_ne
  have h_lo_idx : ((10).digits n).length - 1 < ((10).digits n).length := by omega
  have h_lo : 10 ^ (((10).digits n).length - 1) ≤ n :=
    (Nat.lt_digits_length_iff hb n).mp h_lo_idx
  have h_hi : n < 10 ^ ((10).digits n).length :=
    Nat.lt_base_pow_length_digits hb
  have ha : ((10).digits n).length ^ List.sum ((10).digits n) = n := h
  refine ⟨hd_pos, ?_, ?_⟩
  · rw [ha]; exact h_lo
  · rw [ha]; exact h_hi

/-- Exact classification of fixed points below 10 (0 <= n < 10). -/
theorem fixed_point_lt_ten_iff (n : ℕ) (hn : n < 10) : a n = n ↔ n = 1 := by
  constructor
  · intro h
    have hb : 1 < (10 : ℕ) := by decide
    have hd_le : ((10).digits n).length ≤ 1 :=
      (Nat.digits_length_le_iff hb n).mpr (by simpa using hn)
    have hd_ge : 1 ≤ ((10).digits n).length := (fixed_point_log_sandwich h).1
    have hd_eq : ((10).digits n).length = 1 := by omega
    have ha : a n = 1 := by
      unfold a
      rw [hd_eq, Nat.one_pow]
    omega
  · rintro rfl
    exact a_1

private theorem list_sum_replicate_zero : ∀ k : ℕ, List.sum (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, list_sum_replicate_zero k]

theorem digits_ten_pow (m : ℕ) :
    (10).digits (10 ^ m) = List.replicate m 0 ++ [1] := by
  have hb : 1 < (10 : ℕ) := by decide
  have hm : 0 < (1 : ℕ) := by decide
  have h1 : (10).digits 1 = [1] := by decide
  simpa [Nat.mul_one, h1] using (Nat.digits_base_pow_mul (b := 10) (k := m) (m := 1) hb hm)

theorem digits_ten_pow_length (m : ℕ) : ((10).digits (10 ^ m)).length = m + 1 := by
  rw [digits_ten_pow]; simp

theorem digits_ten_pow_sum (m : ℕ) : List.sum ((10).digits (10 ^ m)) = 1 := by
  rw [digits_ten_pow, List.sum_append, list_sum_replicate_zero]
  rfl

theorem digits_mul_ten_pow_sum {c : ℕ} (hc : 0 < c) (k s : ℕ) :
    List.sum ((10).digits ((c * 10 ^ k) ^ s)) = List.sum ((10).digits (c ^ s)) := by
  have hb : 1 < (10 : ℕ) := by decide
  have hcs : 0 < c ^ s := Nat.pow_pos hc
  have hpow : (c * 10 ^ k) ^ s = 10 ^ (k * s) * c ^ s := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm]
  rw [hpow, Nat.digits_base_pow_mul hb hcs, List.sum_append, list_sum_replicate_zero, Nat.zero_add]

private theorem lt_ten_pow_of_pos : ∀ k : ℕ, 1 ≤ k → k + 1 < 10 ^ k
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih : (k + 1) + 1 < 10 ^ (k + 1) := lt_ten_pow_of_pos (k + 1) (by omega)
    have hpow : 10 ^ (k + 2) = 10 ^ (k + 1) * 10 := Nat.pow_succ 10 (k + 1)
    omega

theorem no_fixed_point_ten_pow (m : ℕ) (hm : 1 ≤ m) : a (10 ^ m) ≠ 10 ^ m := by
  intro h
  have hl : ((10).digits (10 ^ m)).length = m + 1 := digits_ten_pow_length m
  have hs : List.sum ((10).digits (10 ^ m)) = 1 := digits_ten_pow_sum m
  have ha : a (10 ^ m) = m + 1 := by
    unfold a
    rw [hl, hs, Nat.pow_one]
  have hlt : m + 1 < 10 ^ m := lt_ten_pow_of_pos m hm
  omega

/-- Infinite family: no integer with 10^k digits (k >= 1) is a fixed point. -/
theorem no_fixed_point_pow10_digits (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (hd : ((10).digits n).length = 10 ^ k) : a n ≠ n := by
  intro h
  set s := List.sum ((10).digits n)
  have hn : n = 10 ^ (k * s) := by
    calc
      n = a n := h.symm
      _ = (10 ^ k) ^ s := by unfold a; rw [hd]
      _ = 10 ^ (k * s) := (Nat.pow_mul 10 k s).symm
  have hs1 : s = 1 := by
    have : s = List.sum ((10).digits (10 ^ (k * s))) := by rw [← hn]
    rw [digits_ten_pow_sum] at this
    exact this
  have hn1 : n = 10 ^ k := by rw [hn, hs1, Nat.mul_one]
  rw [hn1, digits_ten_pow_length] at hd
  have hlt : k + 1 < 10 ^ k := lt_ten_pow_of_pos k hk
  omega

theorem digits_sum_mod_add_div : ∀ (m n : ℕ),
    List.sum ((10).digits n) =
      List.sum ((10).digits (n % 10 ^ m)) + List.sum ((10).digits (n / 10 ^ m))
  | 0, n => by simp [Nat.mod_one]
  | m + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hb : 1 < (10 : ℕ) := by decide
      have hpow : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hdiv_div : n / (10 * 10 ^ m) = (n / 10) / 10 ^ m := (Nat.div_div_eq_div_mul n 10 (10 ^ m)).symm
      rw [hdiv_div, Nat.digits_def' hb hpos, List.sum_cons, digits_sum_mod_add_div m (n / 10)]
      rcases Nat.eq_zero_or_pos (n % (10 * 10 ^ m)) with hmod0 | hmod_pos
      · have h10 : n % 10 = 0 := by
          have : (n % (10 * 10 ^ m)) % 10 = n % 10 := Nat.mod_mul_right_mod n 10 (10 ^ m)
          omega
        have hq0 : (n / 10) % 10 ^ m = 0 := by
          have : (n % (10 * 10 ^ m)) / 10 = (n / 10) % 10 ^ m :=
            Nat.mod_mul_right_div_self n 10 (10 ^ m)
          omega
        simp [hmod0, h10, hq0]
      · rw [Nat.digits_def' hb hmod_pos, List.sum_cons,
          Nat.mod_mul_right_mod n 10 (10 ^ m),
          Nat.mod_mul_right_div_self n 10 (10 ^ m),
          Nat.add_assoc]

private theorem digits_sum_of_lt_ten {n : ℕ} (h : n < 10) : List.sum ((10).digits n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rfl
  · have hb : 1 < (10 : ℕ) := by decide
    rw [Nat.digits_def' hb hpos, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp

/-- Short-circuiting O(log d)-depth divide-and-conquer digit sum (depth 8 covers up to 256 digits). -/
def decSumTree : ℕ → ℕ → ℕ
  | 0, n => n % 10
  | k + 1, n =>
    if Nat.ble n 9 then n
    else decSumTree k (n % 10 ^ (2 ^ k)) + decSumTree k (n / 10 ^ (2 ^ k))

theorem decSumTree_eq_digits_sum : ∀ (k n : ℕ), n < 10 ^ (2 ^ k) →
    decSumTree k n = List.sum ((10).digits n)
  | 0, n, hn => by
    have h10 : n < 10 := by simpa using hn
    rw [decSumTree, Nat.mod_eq_of_lt h10, digits_sum_of_lt_ten h10]
  | k + 1, n, hn => by
    unfold decSumTree
    split
    · next h9 =>
      have hle : n ≤ 9 := Nat.ble_eq.mp h9
      exact (digits_sum_of_lt_ten (by omega)).symm
    · next h9 =>
      have hlt_mod : n % 10 ^ (2 ^ k) < 10 ^ (2 ^ k) :=
        Nat.mod_lt n (Nat.pow_pos (by decide))
      have hlt_div : n / 10 ^ (2 ^ k) < 10 ^ (2 ^ k) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        have hpow : 10 ^ (2 ^ (k + 1)) = 10 ^ (2 ^ k) * 10 ^ (2 ^ k) := by
          rw [← Nat.pow_add, ← Nat.two_mul, Nat.mul_comm, Nat.pow_succ]
        simpa [hpow] using hn
      rw [decSumTree_eq_digits_sum k _ hlt_mod,
        decSumTree_eq_digits_sum k _ hlt_div, ← digits_sum_mod_add_div]

/-- Depth-8 reflective exponent-window checker (2^8 = 256 digits). -/
def validExps8 (d : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | s, k + 1 =>
    ((d == 2 && s == 5) || (decSumTree 8 (d ^ s) != s)) &&
      validExps8 d (s + 1) k

def validBracket8 (d sLo k : ℕ) : Bool :=
  Nat.ble 2 d &&
  Nat.ble d 256 &&
  Nat.ble 1 sLo &&
  Nat.ble (d ^ (sLo - 1) + 1) (10 ^ (d - 1)) &&
  Nat.ble (10 ^ d) (d ^ (sLo + k)) &&
  validExps8 d sLo k

theorem validExps8_sound {d sLo k s : ℕ}
    (hv : validExps8 d sLo k = true) (hlo : sLo ≤ s) (hhi : s < sLo + k)
    (hlen : d ^ s < 10 ^ 256)
    (hsum : List.sum ((10).digits (d ^ s)) = s) : d = 2 ∧ s = 5 := by
  induction k generalizing sLo with
  | zero => omega
  | succ k ih =>
    simp only [validExps8, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne] at hv
    rcases Nat.eq_or_lt_of_le hlo with rfl | hgt
    · rcases hv.1 with h25 | hne
      · exact h25
      · have hlen8 : d ^ sLo < 10 ^ (2 ^ 8) := by simpa using hlen
        rw [decSumTree_eq_digits_sum 8 (d ^ sLo) hlen8] at hne
        exact absurd hsum hne
    · exact ih hv.2 (by omega) (by omega)

theorem validBracket8_sound {d sLo k n : ℕ}
    (hv : validBracket8 d sLo k = true)
    (hd : ((10).digits n).length = d)
    (hfix : a n = n) : n = 32 := by
  simp only [validBracket8, Bool.and_eq_true, Nat.ble_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hd2, hd256⟩, _⟩, h_below_le⟩, h_above⟩, hexps⟩
  have hd1 : 1 < d := by omega
  have h_below : d ^ (sLo - 1) < 10 ^ (d - 1) := by omega
  obtain ⟨_, h_lo_n, h_hi_n⟩ := fixed_point_log_sandwich hfix
  rw [hd] at h_lo_n h_hi_n
  set s := List.sum ((10).digits n)
  have hn : n = d ^ s := by
    calc
      n = a n := hfix.symm
      _ = d ^ s := by unfold a; rw [hd]
  have hlt1 : d ^ (sLo - 1) < d ^ s := Nat.lt_of_lt_of_le h_below h_lo_n
  have hlt2 : d ^ s < d ^ (sLo + k) := Nat.lt_of_lt_of_le h_hi_n h_above
  have hs_gt : sLo - 1 < s := (Nat.pow_lt_pow_iff_right hd1).mp hlt1
  have hs_lt : s < sLo + k := (Nat.pow_lt_pow_iff_right hd1).mp hlt2
  have hsum : List.sum ((10).digits (d ^ s)) = s := by rw [← hn]
  have hpow256 : 10 ^ d ≤ 10 ^ 256 := Nat.pow_le_pow_right (by decide) hd256
  have hlen256 : d ^ s < 10 ^ 256 := Nat.lt_of_lt_of_le h_hi_n hpow256
  obtain ⟨rfl, h5⟩ := validExps8_sound hexps (by omega) hs_lt hlen256 hsum
  rw [hn, h5]
  rfl

def checkBrackets8 : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | expectedD, (d, sLo, k) :: rest =>
    (d == expectedD) && validBracket8 d sLo k && checkBrackets8 (expectedD + 1) rest

theorem checkBrackets8_sound :
    ∀ (startD : ℕ) (L : List (ℕ × ℕ × ℕ)) {n : ℕ},
      checkBrackets8 startD L = true →
      startD ≤ ((10).digits n).length →
      ((10).digits n).length < startD + L.length →
      a n = n → n = 32
  | _, [], _, _, hlo, hhi, _ => by simp at hhi; omega
  | startD, (d, sLo, k) :: rest, n, hchk, hlo, hhi, hfix => by
    simp only [checkBrackets8, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨rfl, hv⟩, hrest⟩
    rcases Nat.eq_or_lt_of_le hlo with hd_eq | hd_gt
    · exact validBracket8_sound hv hd_eq.symm hfix
    · apply checkBrackets8_sound (d + 1) rest hrest (by omega)
      simp only [List.length_cons] at hhi
      omega
      exact hfix

def brackets_2_21 : List (ℕ × ℕ × ℕ) := [(2, 4, 3), (3, 5, 2), (4, 5, 2), (5, 6, 2), (6, 7, 1), (7, 8, 1), (8, 8, 1), (9, 9, 1), (10, 9, 1), (11, 10, 1), (12, 11, 1), (13, 11, 1), (14, 12, 1), (15, 12, 1), (16, 13, 1), (17, 14, 0), (18, 14, 1), (19, 15, 0), (20, 15, 1), (21, 16, 0)]
theorem brackets_2_21_ok : checkBrackets8 2 brackets_2_21 = true := rfl
def brackets_22_41 : List (ℕ × ℕ × ℕ) := [(22, 16, 1), (23, 17, 0), (24, 17, 1), (25, 18, 0), (26, 18, 1), (27, 19, 0), (28, 19, 1), (29, 20, 0), (30, 20, 1), (31, 21, 0), (32, 21, 1), (33, 22, 0), (34, 22, 1), (35, 23, 0), (36, 23, 1), (37, 23, 1), (38, 24, 1), (39, 24, 1), (40, 25, 0), (41, 25, 1)]
theorem brackets_22_41_ok : checkBrackets8 22 brackets_22_41 = true := rfl
def brackets_42_61 : List (ℕ × ℕ × ℕ) := [(42, 26, 0), (43, 26, 1), (44, 27, 0), (45, 27, 1), (46, 28, 0), (47, 28, 1), (48, 28, 1), (49, 29, 0), (50, 29, 1), (51, 30, 0), (52, 30, 1), (53, 31, 0), (54, 31, 1), (55, 32, 0), (56, 32, 1), (57, 32, 1), (58, 33, 0), (59, 33, 1), (60, 34, 0), (61, 34, 1)]
theorem brackets_42_61_ok : checkBrackets8 42 brackets_42_61 = true := rfl
def brackets_62_81 : List (ℕ × ℕ × ℕ) := [(62, 35, 0), (63, 35, 1), (64, 35, 1), (65, 36, 0), (66, 36, 1), (67, 37, 0), (68, 37, 1), (69, 37, 1), (70, 38, 0), (71, 38, 1), (72, 39, 0), (73, 39, 1), (74, 40, 0), (75, 40, 0), (76, 40, 1), (77, 41, 0), (78, 41, 1), (79, 42, 0), (80, 42, 1), (81, 42, 1)]
theorem brackets_62_81_ok : checkBrackets8 62 brackets_62_81 = true := rfl
def brackets_82_100 : List (ℕ × ℕ × ℕ) := [(82, 43, 0), (83, 43, 1), (84, 44, 0), (85, 44, 1), (86, 44, 1), (87, 45, 0), (88, 45, 1), (89, 46, 0), (90, 46, 1), (91, 46, 1), (92, 47, 0), (93, 47, 1), (94, 48, 0), (95, 48, 1), (96, 48, 1), (97, 49, 0), (98, 49, 1), (99, 50, 0), (100, 50, 0)]
theorem brackets_82_100_ok : checkBrackets8 82 brackets_82_100 = true := rfl
def brackets_101_128 : List (ℕ × ℕ × ℕ) := [(101, 50, 1), (102, 51, 0), (103, 51, 1), (104, 52, 0), (105, 52, 0), (106, 52, 1), (107, 53, 0), (108, 53, 1), (109, 54, 0), (110, 54, 0), (111, 54, 1), (112, 55, 0), (113, 55, 1), (114, 55, 1), (115, 56, 0), (116, 56, 1), (117, 57, 0), (118, 57, 0), (119, 57, 1), (120, 58, 0), (121, 58, 1), (122, 58, 1), (123, 59, 0), (124, 59, 1), (125, 60, 0), (126, 60, 0), (127, 60, 1), (128, 61, 0)]
theorem brackets_101_128_ok : checkBrackets8 101 brackets_101_128 = true := rfl
def brackets_129_160 : List (ℕ × ℕ × ℕ) := [(129, 61, 1), (130, 62, 0), (131, 62, 0), (132, 62, 1), (133, 63, 0), (134, 63, 0), (135, 63, 1), (136, 64, 0), (137, 64, 1), (138, 65, 0), (139, 65, 0), (140, 65, 1), (141, 66, 0), (142, 66, 0), (143, 66, 1), (144, 67, 0), (145, 67, 1), (146, 67, 1), (147, 68, 0), (148, 68, 1), (149, 69, 0), (150, 69, 0), (151, 69, 1), (152, 70, 0), (153, 70, 1), (154, 70, 1), (155, 71, 0), (156, 71, 1), (157, 72, 0), (158, 72, 0), (159, 72, 1), (160, 73, 0)]
theorem brackets_129_160_ok : checkBrackets8 129 brackets_129_160 = true := rfl
def brackets_161_192 : List (ℕ × ℕ × ℕ) := [(161, 73, 0), (162, 73, 1), (163, 74, 0), (164, 74, 1), (165, 74, 1), (166, 75, 0), (167, 75, 1), (168, 76, 0), (169, 76, 0), (170, 76, 1), (171, 77, 0), (172, 77, 0), (173, 77, 1), (174, 78, 0), (175, 78, 1), (176, 78, 1), (177, 79, 0), (178, 79, 1), (179, 80, 0), (180, 80, 0), (181, 80, 1), (182, 81, 0), (183, 81, 0), (184, 81, 1), (185, 82, 0), (186, 82, 0), (187, 82, 1), (188, 83, 0), (189, 83, 1), (190, 83, 1), (191, 84, 0), (192, 84, 1)]
theorem brackets_161_192_ok : checkBrackets8 161 brackets_161_192 = true := rfl
def brackets_193_224 : List (ℕ × ℕ × ℕ) := [(193, 85, 0), (194, 85, 0), (195, 85, 1), (196, 86, 0), (197, 86, 0), (198, 86, 1), (199, 87, 0), (200, 87, 0), (201, 87, 1), (202, 88, 0), (203, 88, 0), (204, 88, 1), (205, 89, 0), (206, 89, 1), (207, 89, 1), (208, 90, 0), (209, 90, 1), (210, 91, 0), (211, 91, 0), (212, 91, 1), (213, 92, 0), (214, 92, 0), (215, 92, 1), (216, 93, 0), (217, 93, 0), (218, 93, 1), (219, 94, 0), (220, 94, 0), (221, 94, 1), (222, 95, 0), (223, 95, 0), (224, 95, 1)]
theorem brackets_193_224_ok : checkBrackets8 193 brackets_193_224 = true := rfl
def brackets_225_256 : List (ℕ × ℕ × ℕ) := [(225, 96, 0), (226, 96, 1), (227, 96, 1), (228, 97, 0), (229, 97, 1), (230, 97, 1), (231, 98, 0), (232, 98, 1), (233, 98, 1), (234, 99, 0), (235, 99, 1), (236, 100, 0), (237, 100, 0), (238, 100, 1), (239, 101, 0), (240, 101, 0), (241, 101, 1), (242, 102, 0), (243, 102, 0), (244, 102, 1), (245, 103, 0), (246, 103, 0), (247, 103, 1), (248, 104, 0), (249, 104, 0), (250, 104, 1), (251, 105, 0), (252, 105, 0), (253, 105, 1), (254, 106, 0), (255, 106, 0), (256, 106, 1)]
theorem brackets_225_256_ok : checkBrackets8 225 brackets_225_256 = true := rfl

/-- Extended kernel-verified classification of all fixed points below 10^256 (0 <= n < 10^256). -/
theorem fixed_point_lt_10_pow_256_iff (n : ℕ) (hn : n < 10 ^ 256) :
    a n = n ↔ n = 1 ∨ n = 32 := by
  constructor
  · intro hfix
    have hb : 1 < (10 : ℕ) := by decide
    have hd_le : ((10).digits n).length ≤ 256 :=
      (Nat.digits_length_le_iff hb n).mpr hn
    have hd_ge : 1 ≤ ((10).digits n).length := (fixed_point_log_sandwich hfix).1
    rcases Nat.lt_or_ge (((10).digits n).length) 2 with hd1 | hd2
    · have hlt10 : n < 10 := by
        have : ((10).digits n).length ≤ 1 := by omega
        simpa using (Nat.digits_length_le_iff hb n).mp this
      exact Or.inl ((fixed_point_lt_ten_iff n hlt10).mp hfix)
    · if h22 : ((10).digits n).length < 22 then
        exact Or.inr (checkBrackets8_sound 2 brackets_2_21 brackets_2_21_ok hd2 h22 hfix)
      else if h42 : ((10).digits n).length < 42 then
        exact Or.inr (checkBrackets8_sound 22 brackets_22_41 brackets_22_41_ok (by omega) h42 hfix)
      else if h62 : ((10).digits n).length < 62 then
        exact Or.inr (checkBrackets8_sound 42 brackets_42_61 brackets_42_61_ok (by omega) h62 hfix)
      else if h82 : ((10).digits n).length < 82 then
        exact Or.inr (checkBrackets8_sound 62 brackets_62_81 brackets_62_81_ok (by omega) h82 hfix)
      else if h101 : ((10).digits n).length < 101 then
        exact Or.inr (checkBrackets8_sound 82 brackets_82_100 brackets_82_100_ok (by omega) h101 hfix)
      else if h129 : ((10).digits n).length < 129 then
        exact Or.inr (checkBrackets8_sound 101 brackets_101_128 brackets_101_128_ok (by omega) h129 hfix)
      else if h161 : ((10).digits n).length < 161 then
        exact Or.inr (checkBrackets8_sound 129 brackets_129_160 brackets_129_160_ok (by omega) h161 hfix)
      else if h193 : ((10).digits n).length < 193 then
        exact Or.inr (checkBrackets8_sound 161 brackets_161_192 brackets_161_192_ok (by omega) h193 hfix)
      else if h225 : ((10).digits n).length < 225 then
        exact Or.inr (checkBrackets8_sound 193 brackets_193_224 brackets_193_224_ok (by omega) h225 hfix)
      else
        have h257 : ((10).digits n).length < 225 + brackets_225_256.length := by
          change ((10).digits n).length < 257
          omega
        exact Or.inr (checkBrackets8_sound 225 brackets_225_256 brackets_225_256_ok (by omega) h257 hfix)
  · rintro (rfl | rfl)
    · exact a_1
    · exact a_32

end OeisA113010Audit256
