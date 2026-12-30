module

public import AlphaGnd.FirstMomentAndShift
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Truncation Repair, Second-Moment Concentration, and Induced-Matching Sandwich

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 core formalization for *Two-Point Concentration of the Independence
Number of Random Regular Graphs* (Sections 5, 6, 8.1, and 9.1; Lemma 5.1, Proposition 6.1,
and Proposition 9.1).

## Contents
1. **Two-line truncation repair and spurious-hump elimination (Proposition 9.1)**:
   - Exact forbidden-pair count comparison between the unrestricted intermediate count
     `F_unr(k, r) = C(k - r, 2) + 2 r (k - r)` and the strict induced-matching count
     `F_str(k, r) = C(k + r, 2) - r`:
     - `F_unr(k, r + 1) - F_unr(k, r) = k - 3r - 1` (turns negative for `r / k > 1/3`),
     - `F_str(k, r + 1) - F_str(k, r) = k + r - 1` (always positive for `k + r ≥ 2`),
     - `F_str(k, r) - F_unr(k, r) = 4 C(r, 2)` (exact omitted pairs inside `P \ M`).
   - Exact sign analysis of the hump polynomial `θ(3θ - 1)` on `(0, 1/3)` vs `(1/3, 1/2]`.
   - Truncation cutoff `r_C(k) = ⌊k / L_n^3⌋`: keeps `r / k ≤ 1 / L_n^3 < 1/3` (for `L_n ≥ 2`)
     and bounds the step ratio `3 a r / k ≤ 3 a / L_n^3`.
   - Well-posedness of the repaired threshold `k* = min {k ∈ [k_lo, k_hi] : ∑_{r ≤ r_C(k)} E(k, r) ≤ ω}`
     avoiding the `k = 0` degeneracy and guaranteeing `S(k* - 1) > ω ≥ S(k*)`.
2. **Range-3 overlap-ratio factorization and exponential bound (Proposition 6.1)**:
   - Exact algebraic cancellation identity (eq. (6.3)) for unequal matching sizes `r_1 ≥ r_2`.
   - Exact exponential bound `(j / l)^l ≤ exp(j / e)` used across the Range-3 sum.
3. **Finite probability spaces, Markov, Cauchy-Schwarz, and Paley-Zygmund**:
   - Self-contained `FinProb Ω` with expectation, variance, and event probability.
   - Markov's inequality, Cauchy-Schwarz, Paley-Zygmund (`P(X > θ E[X]) ≥ (1 - θ)^2 (E X)^2 / E[X^2]`),
     and the exact second-moment concentration bounds:
     `Var(X) / (E X)^2 ≤ ε → P(X = 0) ≤ ε / (1 + ε) ≤ ε` and
     `E[X^2] ≤ (1 + δ) μ^2 + C μ → P(X = 0) ≤ δ + C / μ`.
4. **Deterministic induced-matching sandwich (Lemma 5.1)**:
   - Formalized for EVERY finite simple graph `G : SimpleGraph V`:
     - Part (i): any induced-matching configuration of order `k` yields an independent set of size `k`
       (`α(G) ≥ k`).
     - Part (ii): if `α(G) = k`, then `G` admits a *relaxed* induced-matching configuration of order `k`.
5. **Exact two-point concentration deduction**:
   - One-point (`{k}`) and two-point (`{u - 1, u}` and `{k, k + 1}`) probability lower bounds
     from upper and lower tail bounds, plus an end-to-end master theorem assembling Markov,
     Paley-Zygmund, and sandwich monotonicity.
-/

@[expose] public section

namespace AlphaGnd

open Finset BigOperators

/-! ## Section 1: Two-Line Truncation Repair and Spurious-Hump Analysis (Proposition 9.1) -/

/-- Forbidden-pair count `C(k - r, 2) + 2 r (k - r)` when edges inside `P \ M` are left
unrestricted (Section 9.1). -/
def unrestrictedForbiddenNat (k r : ℕ) : ℕ :=
  (k - r).choose 2 + 2 * r * (k - r)

/-- Forbidden-pair count `C(k + r, 2) - r` for exact induced-matching configurations
(Section 5). -/
def strictForbiddenNat (k r : ℕ) : ℕ :=
  (k + r).choose 2 - r

/-- Helper casting `Nat.choose m 2` to `ℝ` as `m * (m - 1) / 2`. -/
theorem cast_choose_two_real (m : ℕ) :
    ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  cases m with
  | zero => simp
  | succ m' =>
    have h := two_mul_choose_two (m' + 1)
    simp only [Nat.add_sub_cancel] at h
    have hr : (2 : ℝ) * ((Nat.choose (m' + 1) 2 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m' : ℝ) := by
      exact_mod_cast h
    push_cast at hr ⊢
    linarith

/-- Real polynomial form of `unrestrictedForbiddenNat` for `r ≤ k`. -/
theorem unrestrictedForbiddenNat_cast {k r : ℕ} (hr : r ≤ k) :
    (unrestrictedForbiddenNat k r : ℝ) =
      ((k : ℝ) - r) * ((k : ℝ) - r - 1) / 2 + 2 * (r : ℝ) * ((k : ℝ) - r) := by
  unfold unrestrictedForbiddenNat
  push_cast
  rw [cast_choose_two_real, Nat.cast_sub hr]

/-- Real polynomial form of `strictForbiddenNat` for `1 ≤ k` and `r ≤ k` (or `r ≤ C(k+r, 2)`). -/
theorem strictForbiddenNat_cast {k r : ℕ} (hkr : r ≤ (k + r).choose 2) :
    (strictForbiddenNat k r : ℝ) =
      ((k : ℝ) + r) * ((k : ℝ) + r - 1) / 2 - (r : ℝ) := by
  unfold strictForbiddenNat
  rw [Nat.cast_sub hkr, cast_choose_two_real]
  push_cast
  ring

/-- Exact forward difference of the unrestricted forbidden-pair count (Section 9.1):
`F_unr(k, r + 1) - F_unr(k, r) = k - 3 r - 1`, which turns negative once `3r + 1 > k` (`r/k > 1/3`). -/
theorem unrestrictedForbidden_diff {k r : ℕ} (hr : r + 1 ≤ k) :
    (unrestrictedForbiddenNat k (r + 1) : ℝ) - (unrestrictedForbiddenNat k r : ℝ) =
      (k : ℝ) - 3 * (r : ℝ) - 1 := by
  rw [unrestrictedForbiddenNat_cast hr, unrestrictedForbiddenNat_cast (Nat.le_of_succ_le hr)]
  push_cast
  ring

/-- Exact forward difference of the strict induced-matching forbidden-pair count:
`F_str(k, r + 1) - F_str(k, r) = k + r - 1`, strictly positive whenever `k + r ≥ 2`. -/
theorem strictForbidden_diff {k r : ℕ} (hk : 1 ≤ k) :
    (strictForbiddenNat k (r + 1) : ℝ) - (strictForbiddenNat k r : ℝ) =
      (k : ℝ) + (r : ℝ) - 1 := by
  have h1 : r ≤ (k + r).choose 2 := by
    have h := two_mul_choose_two (k + r)
    cases r with
    | zero => exact Nat.zero_le _
    | succ r' =>
      have : 2 * (r' + 1) ≤ (k + (r' + 1)) * (k + (r' + 1) - 1) := by
        have hk1 : k + (r' + 1) - 1 = k + r' := by omega
        rw [hk1]
        nlinarith
      omega
  have h2 : r + 1 ≤ (k + (r + 1)).choose 2 := by
    have h := two_mul_choose_two (k + (r + 1))
    have hk1 : k + (r + 1) - 1 = k + r := by omega
    rw [hk1] at h
    have : 2 * (r + 1) ≤ (k + (r + 1)) * (k + r) := by nlinarith
    omega
  rw [strictForbiddenNat_cast h2, strictForbiddenNat_cast h1]
  push_cast
  ring

/-- Exact gap between strict and unrestricted forbidden-pair counts:
`F_str(k, r) - F_unr(k, r) = 4 * C(r, 2)` (the `2r(r - 1)` pairs inside `P \ M`). -/
theorem strict_sub_unrestricted_eq {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    (strictForbiddenNat k r : ℝ) - (unrestrictedForbiddenNat k r : ℝ) =
      4 * ((r.choose 2 : ℕ) : ℝ) := by
  have h1 : r ≤ (k + r).choose 2 := by
    have h := two_mul_choose_two (k + r)
    cases r with
    | zero => exact Nat.zero_le _
    | succ r' =>
      have hk1 : k + (r' + 1) - 1 = k + r' := by omega
      rw [hk1] at h
      have : 2 * (r' + 1) ≤ (k + (r' + 1)) * (k + r') := by nlinarith
      omega
  rw [strictForbiddenNat_cast h1, unrestrictedForbiddenNat_cast hr, cast_choose_two_real]
  ring

/-- Leading log-expectation hump polynomial `θ(3θ - 1)` for `r = θ k` (Section 9.1). -/
def humpPoly (θ : ℝ) : ℝ := θ * (3 * θ - 1)

theorem humpPoly_neg_of_lt_one_third {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 3) :
    humpPoly θ < 0 := by
  unfold humpPoly
  nlinarith

theorem humpPoly_zero_at_one_third : humpPoly (1 / 3) = 0 := by
  unfold humpPoly
  norm_num

theorem humpPoly_pos_of_gt_one_third {θ : ℝ} (h1 : 1 / 3 < θ) :
    0 < humpPoly θ := by
  unfold humpPoly
  nlinarith

/-- Repaired matching-size truncation cutoff `r_C(k) = ⌊k / L_n^3⌋` (Proposition 9.1). -/
noncomputable def rCutoff (k : ℕ) (Ln : ℝ) : ℕ :=
  Nat.floor ((k : ℝ) / Ln ^ 3)

/-- Any truncated matching size `r ≤ r_C(k)` satisfies `r / k ≤ 1 / L_n^3`. -/
theorem rCutoff_ratio_le {k r : ℕ} {Ln : ℝ} (hk : 0 < k) (hLn : 0 < Ln)
    (hr : r ≤ rCutoff k Ln) :
    (r : ℝ) / (k : ℝ) ≤ 1 / Ln ^ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_le : (r : ℝ) ≤ (k : ℝ) / Ln ^ 3 := by
    have h1 : (r : ℝ) ≤ (rCutoff k Ln : ℝ) := Nat.cast_le.mpr hr
    have h2 : (rCutoff k Ln : ℝ) ≤ (k : ℝ) / Ln ^ 3 :=
      Nat.floor_le (div_nonneg (le_of_lt hk_pos) (by positivity))
    linarith
  rw [div_le_iff₀ hk_pos]
  calc (r : ℝ) ≤ (k : ℝ) / Ln ^ 3 := hr_le
    _ = 1 / Ln ^ 3 * (k : ℝ) := by ring

/-- For `L_n ≥ 2`, the truncated region `r ≤ r_C(k)` stays strictly inside the hump-free zone
`r / k ≤ 1 / 8 < 1 / 3`, so `humpPoly (r / k) ≤ 0`. -/
theorem rCutoff_hump_free {k r : ℕ} {Ln : ℝ} (hk : 0 < k) (hLn : 2 ≤ Ln)
    (hr : r ≤ rCutoff k Ln) :
    (r : ℝ) / (k : ℝ) ≤ 1 / 8 ∧ humpPoly ((r : ℝ) / (k : ℝ)) ≤ 0 := by
  have hLn_pos : 0 < Ln := by linarith
  have hratio := rCutoff_ratio_le hk hLn_pos hr
  have hcube : (8 : ℝ) ≤ Ln ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ Ln ^ 3 := by gcongr
  have hinv : 1 / Ln ^ 3 ≤ (1 : ℝ) / 8 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact hcube
  have hle : (r : ℝ) / (k : ℝ) ≤ 1 / 8 := le_trans hratio hinv
  have hnonneg : 0 ≤ (r : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k)
  refine ⟨hle, ?_⟩
  unfold humpPoly
  nlinarith

/-- Step-ratio repair bound (Proposition 9.1): for `r ≤ r_C(k)` and `0 ≤ a ≤ C * L_n`,
the corrected exponent `3 a r / k` is bounded by `3 C / L_n^2`. -/
theorem truncation_step_ratio_bound {k r : ℕ} {a C Ln : ℝ}
    (hk : 0 < k) (hLn : 0 < Ln) (ha0 : 0 ≤ a) (haC : a ≤ C * Ln)
    (hr : r ≤ rCutoff k Ln) :
    3 * a * (r : ℝ) / (k : ℝ) ≤ 3 * C / Ln ^ 2 := by
  have hratio := rCutoff_ratio_le hk hLn hr
  have h1 : 3 * a * (r : ℝ) / (k : ℝ) = 3 * a * ((r : ℝ) / (k : ℝ)) := by ring
  rw [h1]
  calc 3 * a * ((r : ℝ) / (k : ℝ))
      ≤ 3 * a * (1 / Ln ^ 3) := by
        exact mul_le_mul_of_nonneg_left hratio (by linarith)
    _ ≤ 3 * (C * Ln) * (1 / Ln ^ 3) := by
        have hpos : 0 ≤ (1 : ℝ) / Ln ^ 3 := by positivity
        nlinarith
    _ = 3 * C / Ln ^ 2 := by
        field_simp [ne_of_gt hLn]

/-- Well-posedness of the repaired intermediate threshold `k*` (Proposition 9.1, eq. (9.1)):
restricting `k ∈ [k_lo, k_hi]` and truncating `r ≤ r_C(k)` guarantees existence of the
minimal `k* ∈ (k_lo, k_hi]` with `S(k*) ≤ ω` and `S(k* - 1) > ω`, avoiding the `k = 0` degeneracy. -/
theorem repaired_threshold_spec (kLo kHi : ℕ) (hLoHi : kLo ≤ kHi)
    (E : ℕ → ℕ → ℝ) (rC : ℕ → ℕ) (ω : ℝ)
    (hLow : ω < ∑ r ∈ Finset.range (rC kLo + 1), E kLo r)
    (hHigh : ∑ r ∈ Finset.range (rC kHi + 1), E kHi r ≤ ω) :
    ∃ kStar : ℕ,
      kLo < kStar ∧ kStar ≤ kHi ∧
      (∑ r ∈ Finset.range (rC kStar + 1), E kStar r ≤ ω) ∧
      (ω < ∑ r ∈ Finset.range (rC (kStar - 1) + 1), E (kStar - 1) r) ∧
      (∀ k, kLo ≤ k → k < kStar → ω < ∑ r ∈ Finset.range (rC k + 1), E k r) := by
  let S : ℕ → ℝ := fun k => ∑ r ∈ Finset.range (rC k + 1), E k r
  classical
  let P : ℕ → Prop := fun k => kLo ≤ k ∧ S k ≤ ω
  have hex : ∃ k, P k := ⟨kHi, hLoHi, hHigh⟩
  let kStar := Nat.find hex
  have hkStar : P kStar := Nat.find_spec hex
  have hkStar_le : kStar ≤ kHi := Nat.find_min' hex ⟨hLoHi, hHigh⟩
  have hkStar_gt : kLo < kStar := by
    by_contra hle
    have heq : kStar = kLo := le_antisymm (not_lt.mp hle) hkStar.1
    rw [heq] at hkStar
    linarith [hkStar.2, hLow]
  have hmin : ∀ k, kLo ≤ k → k < kStar → ω < S k := by
    intro k hklo hklt
    have hnot := Nat.find_min hex hklt
    exact lt_of_not_ge fun hle => hnot ⟨hklo, hle⟩
  have hpred : ω < S (kStar - 1) := hmin (kStar - 1) (by omega) (by omega)
  exact ⟨kStar, hkStar_gt, hkStar_le, hkStar.2, hpred, hmin⟩

/-! ## Section 2: Range-3 Overlap-Ratio Algebra and Exponential Bound (Proposition 6.1) -/

/-- Exact algebraic cancellation identity in Range 3 of the second moment (Section 6, eq. (6.3)):
for unequal matching sizes `r_1 ≥ r_2`, `h = r_1 - r_2`, `b + h = j`, and `h ≤ l ≤ 2j`,
all powers of `k, j, p` collapse into `(k n q^k p^2)^b * p^h * r_1^l j^l / (l^l (l-h)^{l-h})`. -/
theorem range3_overlap_algebraic_factorization
    {k j n qk r1 l lh p : ℝ}
    (hk : k ≠ 0) (hj : j ≠ 0) (hl : l ≠ 0) (hlh : lh ≠ 0)
    {b h jNat lNat : ℕ} (hbh : b + h = jNat) (hhl : h ≤ lNat) (hlj : lNat ≤ 2 * jNat) :
    (k / j) ^ jNat * (n * qk / j) ^ b * (r1 * j / (k * l)) ^ lNat *
        (j * k * p / lh) ^ (lNat - h) * (j * p) ^ (2 * jNat - lNat) =
      (k * n * qk * p ^ 2) ^ b * p ^ h *
        (r1 ^ lNat * j ^ lNat / (l ^ lNat * lh ^ (lNat - h))) := by
  have hk_exp : k ^ jNat * k ^ (lNat - h) = k ^ b * k ^ lNat := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hj_exp : j ^ (lNat - h) * j ^ (2 * jNat - lNat) = j ^ jNat * j ^ b := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hp_exp : p ^ (lNat - h) * p ^ (2 * jNat - lNat) = (p ^ 2) ^ b * p ^ h := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    omega
  have h1 : (k / j) ^ jNat = k ^ jNat / j ^ jNat := div_pow _ _ _
  have h2 : (n * qk / j) ^ b = n ^ b * qk ^ b / j ^ b := by rw [div_pow, mul_pow]
  have h3 : (r1 * j / (k * l)) ^ lNat = r1 ^ lNat * j ^ lNat / (k ^ lNat * l ^ lNat) := by
    rw [div_pow, mul_pow, mul_pow]
  have h4 : (j * k * p / lh) ^ (lNat - h) =
      j ^ (lNat - h) * k ^ (lNat - h) * p ^ (lNat - h) / lh ^ (lNat - h) := by
    rw [div_pow, mul_pow, mul_pow]
  have h5 : (j * p) ^ (2 * jNat - lNat) = j ^ (2 * jNat - lNat) * p ^ (2 * jNat - lNat) :=
    mul_pow _ _ _
  have h6 : (k * n * qk * p ^ 2) ^ b = k ^ b * n ^ b * qk ^ b * (p ^ 2) ^ b := by
    rw [mul_pow, mul_pow, mul_pow]
  rw [h1, h2, h3, h4, h5, h6]
  have hjj : j ^ jNat ≠ 0 := pow_ne_zero _ hj
  have hjb : j ^ b ≠ 0 := pow_ne_zero _ hj
  have hkl : k ^ lNat ≠ 0 := pow_ne_zero _ hk
  have hll : l ^ lNat ≠ 0 := pow_ne_zero _ hl
  have hlhl : lh ^ (lNat - h) ≠ 0 := pow_ne_zero _ hlh
  field_simp [hjj, hjb, hkl, hll, hlhl]
  calc k ^ jNat * n ^ b * qk ^ b * r1 ^ lNat * j ^ (lNat - h) * k ^ (lNat - h) *
        p ^ (lNat - h) * j ^ (2 * jNat - lNat) * p ^ (2 * jNat - lNat)
      = (k ^ jNat * k ^ (lNat - h)) * (j ^ (lNat - h) * j ^ (2 * jNat - lNat)) *
        (p ^ (lNat - h) * p ^ (2 * jNat - lNat)) * (n ^ b * qk ^ b * r1 ^ lNat) := by ring
    _ = (k ^ b * k ^ lNat) * (j ^ jNat * j ^ b) * ((p ^ 2) ^ b * p ^ h) *
        (n ^ b * qk ^ b * r1 ^ lNat) := by rw [hk_exp, hj_exp, hp_exp]
    _ = j ^ jNat * n ^ b * qk ^ b * j ^ b * r1 ^ lNat * k ^ lNat *
        k ^ b * (p ^ 2) ^ b * p ^ h := by ring

/-- Exact elementary bound `(j / l)^l ≤ exp(j / e)` for all `j > 0` and positive integers `l`
(used twice in Section 6, Proposition 6.1: `(j / b)^b ≤ e^{j/e}` and `(j / l)^l ≤ e^{j/e}`). -/
theorem pow_div_le_exp_div_e {j : ℝ} {l : ℕ} (hj : 0 < j) (hl : 0 < l) :
    (j / (l : ℝ)) ^ l ≤ Real.exp (j / Real.exp 1) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have harg_pos : 0 < j / (Real.exp 1 * (l : ℝ)) := by positivity
  have hlog := Real.log_le_sub_one_of_pos harg_pos
  have hlog_eq : Real.log (j / (Real.exp 1 * (l : ℝ))) = Real.log (j / (l : ℝ)) - 1 := by
    rw [show j / (Real.exp 1 * (l : ℝ)) = (j / (l : ℝ)) / Real.exp 1 by ring]
    rw [Real.log_div (ne_of_gt (div_pos hj hl_pos)) (ne_of_gt he_pos), Real.log_exp]
  rw [hlog_eq] at hlog
  have hmul : (l : ℝ) * Real.log (j / (l : ℝ)) ≤ j / Real.exp 1 := by
    have h1 : Real.log (j / (l : ℝ)) ≤ j / (Real.exp 1 * (l : ℝ)) := by linarith
    calc (l : ℝ) * Real.log (j / (l : ℝ))
        ≤ (l : ℝ) * (j / (Real.exp 1 * (l : ℝ))) := mul_le_mul_of_nonneg_left h1 (le_of_lt hl_pos)
      _ = j / Real.exp 1 := by field_simp [ne_of_gt hl_pos, ne_of_gt he_pos]
  have hpow : (j / (l : ℝ)) ^ l = Real.exp ((l : ℝ) * Real.log (j / (l : ℝ))) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos hj hl_pos) l)]
  rw [hpow]
  exact Real.exp_le_exp.mpr hmul

/-! ## Section 3: Finite Probability Spaces, Markov, Cauchy-Schwarz, and Paley-Zygmund -/

/-- A finite probability space on a finite type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w_eq_one : ∑ ω : Ω, w ω = 1

namespace FinProb

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real random variable on `FinProb Ω`. -/
def expect (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * X ω

/-- Variance `E[(X - E[X])^2]` on `FinProb Ω`. -/
def variance (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  μ.expect (fun ω => (X ω - μ.expect X) ^ 2)

/-- Probability of an event `P : Ω → Prop`. -/
noncomputable def probEvent (μ : FinProb Ω) (P : Ω → Prop) : ℝ :=
  letI := Classical.decPred P
  ∑ ω : Ω, if P ω then μ.w ω else 0

theorem expect_const (μ : FinProb Ω) (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_w_eq_one, one_mul]

theorem expect_add (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem expect_sub (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω - Y ω) = μ.expect X - μ.expect Y := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem expect_const_mul (μ : FinProb Ω) (c : ℝ) (X : Ω → ℝ) :
    μ.expect (fun ω => c * X ω) = c * μ.expect X := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem expect_nonneg (μ : FinProb Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ μ.expect X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.w_nonneg ω) (hX ω)

theorem expect_mono (μ : FinProb Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    μ.expect X ≤ μ.expect Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.w_nonneg ω)

theorem variance_eq_second_moment_sub_sq (μ : FinProb Ω) (X : Ω → ℝ) :
    μ.variance X = μ.expect (fun ω => (X ω) ^ 2) - (μ.expect X) ^ 2 := by
  unfold variance
  have hexp : (fun ω => (X ω - μ.expect X) ^ 2) =
      fun ω => (X ω) ^ 2 - 2 * μ.expect X * X ω + (μ.expect X) ^ 2 := by
    funext ω; ring
  rw [hexp, expect_add, expect_sub, expect_const,
    show (fun ω => 2 * μ.expect X * X ω) = fun ω => (2 * μ.expect X) * X ω from rfl,
    expect_const_mul]
  ring

theorem variance_nonneg (μ : FinProb Ω) (X : Ω → ℝ) : 0 ≤ μ.variance X :=
  μ.expect_nonneg fun _ => sq_nonneg _

theorem probEvent_nonneg (μ : FinProb Ω) (P : Ω → Prop) : 0 ≤ μ.probEvent P := by
  unfold probEvent
  classical
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact μ.w_nonneg ω
  · exact le_rfl

theorem probEvent_le_one (μ : FinProb Ω) (P : Ω → Prop) : μ.probEvent P ≤ 1 := by
  unfold probEvent
  classical
  rw [← μ.sum_w_eq_one]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs
  · exact le_rfl
  · exact μ.w_nonneg ω

theorem probEvent_mono (μ : FinProb Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    μ.probEvent P ≤ μ.probEvent Q := by
  unfold probEvent
  classical
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with hp hq
  · exact le_rfl
  · exact absurd (h ω hp) hq
  · exact μ.w_nonneg ω
  · exact le_rfl

theorem probEvent_compl (μ : FinProb Ω) (P : Ω → Prop) :
    μ.probEvent (fun ω => ¬ P ω) = 1 - μ.probEvent P := by
  unfold probEvent
  have hsum :
      (∑ ω : Ω, @ite ℝ ((fun ω => ¬ P ω) ω) (Classical.decPred (fun ω => ¬ P ω) ω) (μ.w ω) 0) +
      (∑ ω : Ω, @ite ℝ (P ω) (Classical.decPred P ω) (μ.w ω) 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← μ.sum_w_eq_one]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : P ω <;> simp [hp]
  linarith

theorem probEvent_union_le (μ : FinProb Ω) (P Q : Ω → Prop) :
    μ.probEvent (fun ω => P ω ∨ Q ω) ≤ μ.probEvent P + μ.probEvent Q := by
  unfold probEvent
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq, μ.w_nonneg ω]

theorem probEvent_eq_expect_ind (μ : FinProb Ω) (P : Ω → Prop) :
    μ.probEvent P = μ.expect (fun ω => @ite ℝ (P ω) (Classical.propDecidable _) 1 0) := by
  unfold probEvent expect
  classical
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : P ω <;> simp [hp]

/-- Markov's inequality on `FinProb Ω`: `P(X ≥ a) ≤ E[X] / a` for `X ≥ 0` and `a > 0`. -/
theorem markov_ge (μ : FinProb Ω) {X : Ω → ℝ} {a : ℝ}
    (ha : 0 < a) (hX : ∀ ω, 0 ≤ X ω) :
    μ.probEvent (fun ω => a ≤ X ω) ≤ μ.expect X / a := by
  rw [le_div_iff₀ ha, probEvent_eq_expect_ind, mul_comm, ← expect_const_mul]
  refine μ.expect_mono fun ω => ?_
  classical
  by_cases h : a ≤ X ω
  · simp [h]
  · simp [h, hX ω]

/-- Unit Markov inequality: `P(X ≥ 1) ≤ E[X]` for `X ≥ 0`. -/
theorem markov_ge_one (μ : FinProb Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    μ.probEvent (fun ω => 1 ≤ X ω) ≤ μ.expect X := by
  have h := μ.markov_ge one_pos hX
  simpa using h

/-- Cauchy-Schwarz inequality on `FinProb Ω`: `(E[X Y])^2 ≤ E[X^2] * E[Y^2]`. -/
theorem cauchy_schwarz (μ : FinProb Ω) (X Y : Ω → ℝ) :
    (μ.expect (fun ω => X ω * Y ω)) ^ 2 ≤
      μ.expect (fun ω => (X ω) ^ 2) * μ.expect (fun ω => (Y ω) ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ μ.expect (fun ω => (t * X ω + Y ω) ^ 2) := fun t =>
    μ.expect_nonneg fun ω => sq_nonneg _
  have hexpand : ∀ t : ℝ, μ.expect (fun ω => (t * X ω + Y ω) ^ 2) =
      t ^ 2 * μ.expect (fun ω => (X ω) ^ 2) +
      2 * t * μ.expect (fun ω => X ω * Y ω) +
      μ.expect (fun ω => (Y ω) ^ 2) := by
    intro t
    have hfun : (fun ω => (t * X ω + Y ω) ^ 2) =
        fun ω => t ^ 2 * (X ω) ^ 2 + 2 * t * (X ω * Y ω) + (Y ω) ^ 2 := by
      funext ω; ring
    rw [hfun, expect_add, expect_add, expect_const_mul, expect_const_mul]
  set A := μ.expect (fun ω => (X ω) ^ 2)
  set B := μ.expect (fun ω => X ω * Y ω)
  set C := μ.expect (fun ω => (Y ω) ^ 2)
  have hA : 0 ≤ A := μ.expect_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have ht := hq (- (C + 1) / (2 * B))
      rw [hexpand, ← hA0] at ht
      have hcalc : (- (C + 1) / (2 * B)) ^ 2 * 0 + 2 * (- (C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hBne]
        ring
      linarith
    rw [hB0, ← hA0]
    simp
  · have ht := hq (- B / A)
    rw [hexpand] at ht
    have hcalc : (- B / A) ^ 2 * A + 2 * (- B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [ne_of_gt hApos]
      ring
    rw [hcalc, div_nonneg_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Second moment is strictly positive whenever `E[X] > 0`. -/
theorem expect_sq_pos_of_expect_pos (μ : FinProb Ω) {X : Ω → ℝ} (hpos : 0 < μ.expect X) :
    0 < μ.expect (fun ω => (X ω) ^ 2) := by
  have hcs := μ.cauchy_schwarz X (fun _ => 1)
  have h1 : μ.expect (fun ω => X ω * 1) = μ.expect X := by
    simp only [mul_one]
  have h2 : μ.expect (fun _ => (1 : ℝ) ^ 2) = 1 := by
    simpa using μ.expect_const 1
  rw [h1, h2, mul_one] at hcs
  nlinarith

/-- Paley-Zygmund inequality on `FinProb Ω`:
for `E[X] > 0` and `θ ∈ [0, 1]`,
`(1 - θ)^2 (E X)^2 / E[X^2] ≤ P(X > θ E[X])`. -/
theorem paley_zygmund (μ : FinProb Ω) {X : Ω → ℝ} {θ : ℝ}
    (hpos : 0 < μ.expect X) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (μ.expect X) ^ 2 / μ.expect (fun ω => (X ω) ^ 2) ≤
      μ.probEvent (fun ω => θ * μ.expect X < X ω) := by
  classical
  let ind : Ω → ℝ := fun ω => if θ * μ.expect X < X ω then 1 else 0
  have hsplit : ∀ ω, X ω ≤ θ * μ.expect X + X ω * ind ω := by
    intro ω
    dsimp only [ind]
    split_ifs with h
    · linarith [mul_nonneg hθ0 (le_of_lt hpos)]
    · linarith [not_lt.mp h]
  have hexp_le : μ.expect X ≤ θ * μ.expect X + μ.expect (fun ω => X ω * ind ω) := by
    calc μ.expect X
        ≤ μ.expect (fun ω => θ * μ.expect X + X ω * ind ω) := μ.expect_mono hsplit
      _ = μ.expect (fun _ => θ * μ.expect X) + μ.expect (fun ω => X ω * ind ω) :=
          μ.expect_add _ _
      _ = θ * μ.expect X + μ.expect (fun ω => X ω * ind ω) := by rw [expect_const]
  have hlow : (1 - θ) * μ.expect X ≤ μ.expect (fun ω => X ω * ind ω) := by linarith
  have hlow_nonneg : 0 ≤ (1 - θ) * μ.expect X := mul_nonneg (by linarith) (le_of_lt hpos)
  have hsq : ((1 - θ) * μ.expect X) ^ 2 ≤ (μ.expect (fun ω => X ω * ind ω)) ^ 2 :=
    sq_le_sq' (by linarith) hlow
  have hcs := μ.cauchy_schwarz X ind
  have hind_sq : μ.expect (fun ω => (ind ω) ^ 2) = μ.probEvent (fun ω => θ * μ.expect X < X ω) := by
    rw [probEvent_eq_expect_ind]
    congr 1
    funext ω
    dsimp only [ind]
    by_cases h : θ * μ.expect X < X ω <;> simp [h]
  rw [hind_sq] at hcs
  have hEX2 : 0 < μ.expect (fun ω => (X ω) ^ 2) := μ.expect_sq_pos_of_expect_pos hpos
  rw [div_le_iff₀ hEX2]
  calc (1 - θ) ^ 2 * (μ.expect X) ^ 2
      = ((1 - θ) * μ.expect X) ^ 2 := by ring
    _ ≤ (μ.expect (fun ω => X ω * ind ω)) ^ 2 := hsq
    _ ≤ μ.expect (fun ω => (X ω) ^ 2) * μ.probEvent (fun ω => θ * μ.expect X < X ω) := hcs
    _ = μ.probEvent (fun ω => θ * μ.expect X < X ω) * μ.expect (fun ω => (X ω) ^ 2) := mul_comm _ _

/-- Zero-threshold Paley-Zygmund: `(E X)^2 / E[X^2] ≤ P(X > 0)`. -/
theorem paley_zygmund_zero (μ : FinProb Ω) {X : Ω → ℝ}
    (hpos : 0 < μ.expect X) :
    (μ.expect X) ^ 2 / μ.expect (fun ω => (X ω) ^ 2) ≤
      μ.probEvent (fun ω => 0 < X ω) := by
  have h := μ.paley_zygmund hpos le_rfl zero_le_one
  simpa using h

/-- Exact second-moment zero-probability bound:
for `X ≥ 0` with `E[X] > 0`, `P(X = 0) ≤ Var(X) / E[X^2]`. -/
theorem prob_eq_zero_le_var_div_second_moment (μ : FinProb Ω) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hpos : 0 < μ.expect X) :
    μ.probEvent (fun ω => X ω = 0) ≤ μ.variance X / μ.expect (fun ω => (X ω) ^ 2) := by
  have hEX2 : 0 < μ.expect (fun ω => (X ω) ^ 2) := μ.expect_sq_pos_of_expect_pos hpos
  have hpz := μ.paley_zygmund_zero hpos
  have heq : (fun ω => X ω = 0) = fun ω => ¬ (0 < X ω) := by
    funext ω
    exact propext ⟨fun h => by linarith, fun h => le_antisymm (not_lt.mp h) (hX ω)⟩
  rw [heq, probEvent_compl, variance_eq_second_moment_sub_sq]
  have h1 : 1 - (μ.expect X) ^ 2 / μ.expect (fun ω => (X ω) ^ 2) =
      (μ.expect (fun ω => (X ω) ^ 2) - (μ.expect X) ^ 2) / μ.expect (fun ω => (X ω) ^ 2) := by
    field_simp [ne_of_gt hEX2]
  linarith

/-- Second-moment concentration lemma (exact sharper and standard forms):
if `X ≥ 0`, `E[X] > 0`, and `Var(X) / (E X)^2 ≤ ε`, then
`P(X = 0) ≤ ε / (1 + ε) ≤ ε`. -/
theorem prob_eq_zero_le_of_var_ratio (μ : FinProb Ω) {X : Ω → ℝ} {ε : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hpos : 0 < μ.expect X)
    (hvar : μ.variance X / (μ.expect X) ^ 2 ≤ ε) :
    μ.probEvent (fun ω => X ω = 0) ≤ ε / (1 + ε) ∧
    μ.probEvent (fun ω => X ω = 0) ≤ ε := by
  have hvar_nn : 0 ≤ μ.variance X := μ.variance_nonneg X
  have hsq_pos : 0 < (μ.expect X) ^ 2 := sq_pos_of_pos hpos
  have hε_nn : 0 ≤ ε := le_trans (div_nonneg hvar_nn (le_of_lt hsq_pos)) hvar
  have h1ε : 0 < 1 + ε := by linarith
  have hEX2 : 0 < μ.expect (fun ω => (X ω) ^ 2) := μ.expect_sq_pos_of_expect_pos hpos
  have hEX2_eq : μ.expect (fun ω => (X ω) ^ 2) = μ.variance X + (μ.expect X) ^ 2 := by
    linarith [μ.variance_eq_second_moment_sub_sq X]
  have hbase := μ.prob_eq_zero_le_var_div_second_moment hX hpos
  have hsharp : μ.variance X / μ.expect (fun ω => (X ω) ^ 2) ≤ ε / (1 + ε) := by
    rw [div_le_div_iff₀ hEX2 h1ε, hEX2_eq]
    have hV : μ.variance X ≤ ε * (μ.expect X) ^ 2 := (div_le_iff₀ hsq_pos).mp hvar
    nlinarith
  have hweak : ε / (1 + ε) ≤ ε := by
    rw [div_le_iff₀ h1ε]
    nlinarith
  exact ⟨le_trans hbase hsharp, le_trans hbase (le_trans hsharp hweak)⟩

/-- Direct Proposition 6.1 interface: if `E[X^2] ≤ (1 + δ) (E X)^2 + C * E[X]` with `E[X] > 0`,
then `P(X = 0) ≤ δ + C / E[X]`. -/
theorem prob_eq_zero_of_second_moment_bound (μ : FinProb Ω) {X : Ω → ℝ} {δ C : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hpos : 0 < μ.expect X)
    (h2 : μ.expect (fun ω => (X ω) ^ 2) ≤ (1 + δ) * (μ.expect X) ^ 2 + C * μ.expect X) :
    μ.probEvent (fun ω => X ω = 0) ≤ δ + C / μ.expect X := by
  have hsq_pos : 0 < (μ.expect X) ^ 2 := sq_pos_of_pos hpos
  have hvar : μ.variance X / (μ.expect X) ^ 2 ≤ δ + C / μ.expect X := by
    rw [variance_eq_second_moment_sub_sq, div_le_iff₀ hsq_pos]
    have hcalc : (δ + C / μ.expect X) * (μ.expect X) ^ 2 =
        δ * (μ.expect X) ^ 2 + C * μ.expect X := by
      field_simp [ne_of_gt hpos]
    linarith
  exact (μ.prob_eq_zero_le_of_var_ratio hX hpos hvar).2

end FinProb

/-! ## Section 4: Deterministic Induced-Matching Sandwich (Lemma 5.1) -/

section InducedMatchingSandwich

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite vertex subset `S` is an independent set in `G` if no two vertices of `S` are adjacent. -/
def IsIndepSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

instance instDecidableIsIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsIndepSet G S) := by
  unfold IsIndepSet
  infer_instance

/-- Independence number `α(G)` of a finite simple graph `G`. -/
def alpha (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ.powerset.filter (IsIndepSet G)).image Finset.card).max.getD 0

theorem card_le_alpha_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsIndepSet G S) : S.card ≤ alpha G := by
  unfold alpha
  have hmem : S.card ∈ (Finset.univ.powerset.filter (IsIndepSet G)).image Finset.card := by
    refine Finset.mem_image.mpr ⟨S, ?_, rfl⟩
    simp [hS]
  have hle := Finset.le_max hmem
  cases hmax : ((Finset.univ.powerset.filter (IsIndepSet G)).image Finset.card).max with
  | bot =>
    rw [hmax] at hle
    exact absurd hle (by simp)
  | coe m =>
    rw [hmax] at hle
    exact WithBot.coe_le_coe.mp hle

theorem exists_isIndepSet_card_alpha (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, IsIndepSet G S ∧ S.card = alpha G := by
  unfold alpha
  have hne : ((Finset.univ.powerset.filter (IsIndepSet G)).image Finset.card).Nonempty := by
    refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
    simp [IsIndepSet]
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm]
  have hmem := Finset.mem_of_max hm
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

theorem alpha_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    alpha G ≤ k ↔ ∀ S : Finset V, IsIndepSet G S → S.card ≤ k := by
  constructor
  · intro h S hS
    exact le_trans (card_le_alpha_of_isIndepSet hS) h
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_isIndepSet_card_alpha G
    rw [← hcard]
    exact h S hS

/-- An induced-matching configuration of order `k` and matching size `r` in `G` (Section 5):
disjoint sets `T` (`|T| = k - r`) and `P` (`|P| = 2r`), together with a fixed-point-free
involution `mate` on `P` such that the induced subgraph `G[T ∪ P]` equals the matching edges
`{u, mate u}` for `u ∈ P`. -/
structure InducedMatchingConfig (G : SimpleGraph V) (k r : ℕ) where
  T : Finset V
  P : Finset V
  mate : V → V
  hr : r ≤ k
  card_T : T.card = k - r
  card_P : P.card = 2 * r
  disj : Disjoint T P
  mate_mem : ∀ u ∈ P, mate u ∈ P
  mate_invol : ∀ u ∈ P, mate (mate u) = u
  mate_adj : ∀ u ∈ P, G.Adj u (mate u)
  induced_iff : ∀ u ∈ T ∪ P, ∀ v ∈ T ∪ P, G.Adj u v ↔ (u ∈ P ∧ v = mate u)

/-- Relaxed exterior coverage condition (Section 5): every vertex `w ∉ T ∪ P` either has
at least one neighbour in `P` or at least two neighbours in `T`. -/
def InducedMatchingConfig.IsRelaxed {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ}
    (cfg : InducedMatchingConfig G k r) : Prop :=
  ∀ w : V, w ∉ cfg.T ∪ cfg.P →
    (∃ u ∈ cfg.P, G.Adj w u) ∨ 2 ≤ (cfg.T.filter (fun v => G.Adj w v)).card

/-- Strict exterior coverage condition (Section 5): every vertex `w ∉ T ∪ P` has at least
two neighbours in `T`. -/
def InducedMatchingConfig.IsStrict {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ}
    (cfg : InducedMatchingConfig G k r) : Prop :=
  ∀ w : V, w ∉ cfg.T ∪ cfg.P → 2 ≤ (cfg.T.filter (fun v => G.Adj w v)).card

omit [Fintype V] in
theorem InducedMatchingConfig.IsStrict.toRelaxed {G : SimpleGraph V} [DecidableRel G.Adj]
    {k r : ℕ} {cfg : InducedMatchingConfig G k r} (h : cfg.IsStrict) : cfg.IsRelaxed :=
  fun w hw => Or.inr (h w hw)

/-- Lemma 5.1(i) (Deterministic sandwich, upper implication):
every induced-matching configuration of order `k` (whether strict, relaxed, or unconstrained)
contains an independent set of size `k`, hence `k ≤ α(G)`. -/
theorem exists_isIndepSet_of_inducedMatchingConfig {G : SimpleGraph V} {k r : ℕ}
    (cfg : InducedMatchingConfig G k r) :
    ∃ I : Finset V, I ⊆ cfg.T ∪ cfg.P ∧ IsIndepSet G I ∧ I.card = k := by
  classical
  let e := Fintype.equivFin V
  let P1 := cfg.P.filter (fun u => e u < e (cfg.mate u))
  let P2 := cfg.P.filter (fun u => e (cfg.mate u) < e u)
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    exact lt_asymm h1 h2
  have hP12_union : P1 ∪ P2 = cfg.P := by
    ext u
    simp only [Finset.mem_union, P1, P2, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      have hne : u ≠ cfg.mate u := (cfg.mate_adj u hu).ne
      have hne' : e u ≠ e (cfg.mate u) := fun h => hne (e.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, hgt⟩
  have hP12_card : P1.card = P2.card := by
    refine Finset.card_bij (fun u _ => cfg.mate u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huP, hlt⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨cfg.mate_mem u huP, ?_⟩
      rw [cfg.mate_invol u huP]
      exact hlt
    · intro u hu v hv heq
      have huP := (Finset.mem_filter.mp hu).1
      have hvP := (Finset.mem_filter.mp hv).1
      have := congrArg cfg.mate heq
      rwa [cfg.mate_invol u huP, cfg.mate_invol v hvP] at this
    · intro v hv
      obtain ⟨hvP, hlt⟩ := Finset.mem_filter.mp hv
      refine ⟨cfg.mate v, Finset.mem_filter.mpr ⟨cfg.mate_mem v hvP, ?_⟩, cfg.mate_invol v hvP⟩
      rw [cfg.mate_invol v hvP]
      exact hlt
  have hP1_card : P1.card = r := by
    have hsum : P1.card + P2.card = cfg.P.card := by
      rw [← Finset.card_union_of_disjoint hP12_disj, hP12_union]
    have hPcard := cfg.card_P
    omega
  refine ⟨cfg.T ∪ P1, ?_, ?_, ?_⟩
  · exact Finset.union_subset_union_right (Finset.filter_subset _ _)
  · intro u hu v hv hadj
    have huA : u ∈ cfg.T ∪ cfg.P := Finset.union_subset_union_right (Finset.filter_subset _ _) hu
    have hvA : v ∈ cfg.T ∪ cfg.P := Finset.union_subset_union_right (Finset.filter_subset _ _) hv
    obtain ⟨huP, rfl⟩ := (cfg.induced_iff u huA v hvA).mp hadj
    have huP1 : u ∈ P1 := by
      rcases Finset.mem_union.mp hu with huT | huP1
      · exact absurd huP (Finset.disjoint_left.mp cfg.disj huT)
      · exact huP1
    have hvP1 : cfg.mate u ∈ P1 := by
      rcases Finset.mem_union.mp hv with hvT | hvP1
      · exact absurd (cfg.mate_mem u huP) (Finset.disjoint_left.mp cfg.disj hvT)
      · exact hvP1
    have h1 := (Finset.mem_filter.mp huP1).2
    have h2 := (Finset.mem_filter.mp hvP1).2
    rw [cfg.mate_invol u huP] at h2
    exact lt_asymm h1 h2
  · have hdisjTP1 : Disjoint cfg.T P1 :=
      Disjoint.mono_right (Finset.filter_subset _ _) cfg.disj
    rw [Finset.card_union_of_disjoint hdisjTP1, cfg.card_T, hP1_card]
    exact Nat.sub_add_cancel cfg.hr

/-- Corollary of Lemma 5.1(i): any induced-matching configuration of order `k` implies `k ≤ α(G)`. -/
theorem le_alpha_of_inducedMatchingConfig {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ}
    (cfg : InducedMatchingConfig G k r) : k ≤ alpha G := by
  obtain ⟨I, _, hI, hcard⟩ := exists_isIndepSet_of_inducedMatchingConfig cfg
  rw [← hcard]
  exact card_le_alpha_of_isIndepSet hI

/-- Lemma 5.1(ii) (Deterministic induced-matching sandwich, lower implication):
if `α(G) = k`, then `G` admits a *relaxed* induced-matching configuration of order `k`. -/
theorem exists_relaxed_config_of_alpha_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hα : alpha G = k) :
    ∃ r : ℕ, ∃ cfg : InducedMatchingConfig G k r, cfg.IsRelaxed := by
  classical
  obtain ⟨S0, hS0_indep, hS0_card⟩ := exists_isIndepSet_card_alpha G
  rw [hα] at hS0_card
  have hcfg0 : Nonempty (InducedMatchingConfig G k 0) :=
    ⟨{ T := S0
       P := ∅
       mate := id
       hr := Nat.zero_le k
       card_T := by simpa using hS0_card
       card_P := by simp
       disj := Finset.disjoint_empty_right S0
       mate_mem := by simp
       mate_invol := by simp
       mate_adj := by simp
       induced_iff := by
         intro u hu v hv
         simp only [Finset.union_empty, Finset.notMem_empty, false_and, iff_false] at hu hv ⊢
         exact hS0_indep u hu v hv }⟩
  let Rset : Finset ℕ := (Finset.range (k + 1)).filter
    (fun r => Nonempty (InducedMatchingConfig G k r))
  have hRne : Rset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), hcfg0⟩⟩
  let rMax := Rset.max' hRne
  have hrMax_mem : rMax ∈ Rset := Finset.max'_mem Rset hRne
  have hrMax_ne : Nonempty (InducedMatchingConfig G k rMax) := (Finset.mem_filter.mp hrMax_mem).2
  obtain ⟨cfg⟩ := hrMax_ne
  refine ⟨rMax, cfg, ?_⟩
  intro w hw
  by_contra hfail
  push Not at hfail
  obtain ⟨hnoP, hTlt⟩ := hfail
  let Nw := cfg.T.filter (fun v => G.Adj w v)
  have hNw_le : Nw.card ≤ 1 := Nat.lt_succ_iff.mp hTlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hNw_le with h0 | h1
  · -- Case 1: w has 0 neighbours in T and 0 in P → enlarge the extracted independent set to k + 1
    obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_isIndepSet_of_inducedMatchingConfig cfg
    have hwI : w ∉ I := fun hw' => hw (hIsub hw')
    have hwinsert : IsIndepSet G (insert w I) := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huI <;>
        rcases Finset.mem_insert.mp hv with rfl | hvI
      · exact G.loopless.irrefl _ hadj
      · rcases Finset.mem_union.mp (hIsub hvI) with hvT | hvP
        · have hvNw : v ∈ Nw := Finset.mem_filter.mpr ⟨hvT, hadj⟩
          have : 0 < Nw.card := Finset.card_pos.mpr ⟨v, hvNw⟩
          omega
        · exact hnoP v hvP hadj
      · rcases Finset.mem_union.mp (hIsub huI) with huT | huP
        · have huNw : u ∈ Nw := Finset.mem_filter.mpr ⟨huT, hadj.symm⟩
          have : 0 < Nw.card := Finset.card_pos.mpr ⟨u, huNw⟩
          omega
        · exact hnoP u huP hadj.symm
      · exact hIind u huI v hvI hadj
    have hle := card_le_alpha_of_isIndepSet hwinsert
    rw [Finset.card_insert_of_notMem hwI, hIcard, hα] at hle
    omega
  · -- Case 2: w has a unique neighbour v₀ ∈ T and 0 in P → augment matching size to rMax + 1
    obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp h1
    have hv0_mem : v0 ∈ Nw := by rw [hv0_eq]; exact Finset.mem_singleton_self v0
    obtain ⟨hv0T, hwv0⟩ := Finset.mem_filter.mp hv0_mem
    have hTpos : 0 < cfg.T.card := Finset.card_pos.mpr ⟨v0, hv0T⟩
    have hTcard := cfg.card_T
    have hr_lt : rMax + 1 ≤ k := by omega
    have hwT : w ∉ cfg.T := fun h => hw (Finset.mem_union_left _ h)
    have hwP : w ∉ cfg.P := fun h => hw (Finset.mem_union_right _ h)
    have hv0P : v0 ∉ cfg.P := Finset.disjoint_left.mp cfg.disj hv0T
    have hwv0_ne : w ≠ v0 := hwv0.ne
    let T' := cfg.T.erase v0
    let P' := insert w (insert v0 cfg.P)
    let mate' : V → V := fun x => if x = w then v0 else if x = v0 then w else cfg.mate x
    have hdisj' : Disjoint T' P' := by
      rw [Finset.disjoint_left]
      intro x hxT' hxP'
      obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hxT'
      rcases Finset.mem_insert.mp hxP' with rfl | hxP''
      · exact hwT hxT
      · rcases Finset.mem_insert.mp hxP'' with rfl | hxP
        · exact hxne rfl
        · exact Finset.disjoint_left.mp cfg.disj hxT hxP
    have hA' : T' ∪ P' = insert w (cfg.T ∪ cfg.P) := by
      ext x
      simp only [T', P', Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hxw : x = w <;> by_cases hxv : x = v0
      · subst hxw; exact absurd hxv hwv0_ne
      · simp [hxw]
      · subst hxv; simp [hv0T]
      · simp [hxw, hxv]
    have hcfg' : InducedMatchingConfig G k (rMax + 1) :=
      { T := T'
        P := P'
        mate := mate'
        hr := hr_lt
        card_T := by
          rw [Finset.card_erase_of_mem hv0T, cfg.card_T]
          omega
        card_P := by
          have hw_not : w ∉ insert v0 cfg.P := by
            simp [hwv0_ne, hwP]
          rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hv0P, cfg.card_P]
          omega
        disj := hdisj'
        mate_mem := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · simp [mate', P']
          · rcases Finset.mem_insert.mp hu1 with rfl | huP
            · simp [mate', P', hwv0_ne.symm]
            · have huw : u ≠ w := fun h => hwP (h ▸ huP)
              have huv : u ≠ v0 := fun h => hv0P (h ▸ huP)
              simp only [mate', huw, huv, ↓reduceIte, P', Finset.mem_insert]
              exact Or.inr (Or.inr (cfg.mate_mem u huP))
        mate_invol := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · simp [mate', hwv0_ne.symm]
          · rcases Finset.mem_insert.mp hu1 with rfl | huP
            · simp [mate', hwv0_ne.symm]
            · have huw : u ≠ w := fun h => hwP (h ▸ huP)
              have huv : u ≠ v0 := fun h => hv0P (h ▸ huP)
              have hmw : cfg.mate u ≠ w := fun h => hwP (h ▸ cfg.mate_mem u huP)
              have hmv : cfg.mate u ≠ v0 := fun h => hv0P (h ▸ cfg.mate_mem u huP)
              simp [mate', huw, huv, hmw, hmv, cfg.mate_invol u huP]
        mate_adj := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · simp [mate', hwv0]
          · rcases Finset.mem_insert.mp hu1 with rfl | huP
            · simp [mate', hwv0_ne.symm, hwv0.symm]
            · have huw : u ≠ w := fun h => hwP (h ▸ huP)
              have huv : u ≠ v0 := fun h => hv0P (h ▸ huP)
              simp [mate', huw, huv, cfg.mate_adj u huP]
        induced_iff := by
          intro u hu v hv
          rw [hA'] at hu hv
          rcases Finset.mem_insert.mp hu with huw_eq | huA <;>
            rcases Finset.mem_insert.mp hv with hvw_eq | hvA
          · rw [huw_eq, hvw_eq]
            simp [mate', hwv0_ne]
          · rw [huw_eq]
            constructor
            · intro hadj
              refine ⟨Finset.mem_insert_self w _, ?_⟩
              simp only [mate', ↓reduceIte]
              rcases Finset.mem_union.mp hvA with hvT | hvP
              · have hvNw : v ∈ Nw := Finset.mem_filter.mpr ⟨hvT, hadj⟩
                rw [hv0_eq] at hvNw
                exact Finset.mem_singleton.mp hvNw
              · exact absurd hadj (hnoP v hvP)
            · rintro ⟨_, hv_eq⟩
              simp only [mate', ↓reduceIte] at hv_eq
              rw [hv_eq]
              exact hwv0
          · rw [hvw_eq]
            constructor
            · intro hadj
              have hu_eq : u = v0 := by
                rcases Finset.mem_union.mp huA with huT | huP
                · have huNw : u ∈ Nw := Finset.mem_filter.mpr ⟨huT, hadj.symm⟩
                  rw [hv0_eq] at huNw
                  exact Finset.mem_singleton.mp huNw
                · exact absurd hadj.symm (hnoP u huP)
              rw [hu_eq]
              refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v0 _), ?_⟩
              simp [mate', hwv0_ne.symm]
            · rintro ⟨huP', hw_eq⟩
              have huw : u ≠ w := fun h => hw (h ▸ huA)
              by_cases huv : u = v0
              · rw [huv]
                exact hwv0.symm
              · simp only [mate', huw, huv, ↓reduceIte] at hw_eq
                have huP : u ∈ cfg.P := by
                  rcases Finset.mem_insert.mp huP' with h | hu1
                  · exact absurd h huw
                  · rcases Finset.mem_insert.mp hu1 with h | huP
                    · exact absurd h huv
                    · exact huP
                exact absurd (hw_eq ▸ cfg.mate_mem u huP) hwP
          · have huw : u ≠ w := fun h => hw (h ▸ huA)
            have hvw : v ≠ w := fun h => hw (h ▸ hvA)
            constructor
            · intro hadj
              obtain ⟨huP, rfl⟩ := (cfg.induced_iff u huA v hvA).mp hadj
              have huv : u ≠ v0 := fun h => hv0P (h ▸ huP)
              refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huP), ?_⟩
              simp [mate', huw, huv]
            · rintro ⟨huP', hv_eq⟩
              by_cases huv : u = v0
              · rw [huv] at hv_eq
                simp only [mate', hwv0_ne.symm, ↓reduceIte] at hv_eq
                exact absurd hv_eq hvw
              · simp only [mate', huw, huv, ↓reduceIte] at hv_eq
                have huP : u ∈ cfg.P := by
                  rcases Finset.mem_insert.mp huP' with h | hu1
                  · exact absurd h huw
                  · rcases Finset.mem_insert.mp hu1 with h | huP
                    · exact absurd h huv
                    · exact huP
                exact (cfg.induced_iff u huA v hvA).mpr ⟨huP, hv_eq⟩ }
    have hmem' : rMax + 1 ∈ Rset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hcfg'⟩⟩
    have hle' := Finset.le_max' Rset (rMax + 1) hmem'
    omega

end InducedMatchingSandwich

/-! ## Section 5: Exact Two-Point Concentration Deductions -/

section TwoPointConcentration

variable {Ω : Type*} [Fintype Ω]

/-- One-point concentration deduction: if `P(α ≤ k - 1) ≤ ε₁` and `P(α ≥ k + 1) ≤ ε₂`,
then `P(α = k) ≥ 1 - ε₁ - ε₂`. -/
theorem one_point_concentration_of_tails (μ : FinProb Ω) (α : Ω → ℤ) (k : ℤ)
    {ε₁ ε₂ : ℝ}
    (hlow : μ.probEvent (fun ω => α ω ≤ k - 1) ≤ ε₁)
    (hhigh : μ.probEvent (fun ω => k + 1 ≤ α ω) ≤ ε₂) :
    1 - ε₁ - ε₂ ≤ μ.probEvent (fun ω => α ω = k) := by
  have hcomp : (fun ω => ¬ (α ω = k)) = fun ω => α ω ≤ k - 1 ∨ k + 1 ≤ α ω := by
    funext ω; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have h1 := μ.probEvent_compl (fun ω => α ω = k)
  rw [hcomp] at h1
  have hu := μ.probEvent_union_le (fun ω => α ω ≤ k - 1) (fun ω => k + 1 ≤ α ω)
  linarith

/-- Two-point concentration on `{u - 1, u}` (exact form of Theorems 1, 3, and 4):
if `P(α ≤ u - 2) ≤ ε₁` and `P(α ≥ u + 1) ≤ ε₂`, then `P(α ∈ {u - 1, u}) ≥ 1 - ε₁ - ε₂`. -/
theorem two_point_concentration_pred (μ : FinProb Ω) (α : Ω → ℤ) (u : ℤ)
    {ε₁ ε₂ : ℝ}
    (hlow : μ.probEvent (fun ω => α ω ≤ u - 2) ≤ ε₁)
    (hhigh : μ.probEvent (fun ω => u + 1 ≤ α ω) ≤ ε₂) :
    1 - ε₁ - ε₂ ≤ μ.probEvent (fun ω => α ω = u - 1 ∨ α ω = u) := by
  have hcomp : (fun ω => ¬ (α ω = u - 1 ∨ α ω = u)) = fun ω => α ω ≤ u - 2 ∨ u + 1 ≤ α ω := by
    funext ω; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have h1 := μ.probEvent_compl (fun ω => α ω = u - 1 ∨ α ω = u)
  rw [hcomp] at h1
  have hu := μ.probEvent_union_le (fun ω => α ω ≤ u - 2) (fun ω => u + 1 ≤ α ω)
  linarith

/-- Two-point concentration on `{k, k + 1}`:
if `P(α ≤ k - 1) ≤ ε₁` and `P(α ≥ k + 2) ≤ ε₂`, then `P(α ∈ {k, k + 1}) ≥ 1 - ε₁ - ε₂`. -/
theorem two_point_concentration_succ (μ : FinProb Ω) (α : Ω → ℤ) (k : ℤ)
    {ε₁ ε₂ : ℝ}
    (hlow : μ.probEvent (fun ω => α ω ≤ k - 1) ≤ ε₁)
    (hhigh : μ.probEvent (fun ω => k + 2 ≤ α ω) ≤ ε₂) :
    1 - ε₁ - ε₂ ≤ μ.probEvent (fun ω => α ω = k ∨ α ω = k + 1) := by
  have hcomp : (fun ω => ¬ (α ω = k ∨ α ω = k + 1)) = fun ω => α ω ≤ k - 1 ∨ k + 2 ≤ α ω := by
    funext ω; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have h1 := μ.probEvent_compl (fun ω => α ω = k ∨ α ω = k + 1)
  rw [hcomp] at h1
  have hu := μ.probEvent_union_le (fun ω => α ω ≤ k - 1) (fun ω => k + 2 ≤ α ω)
  linarith

/-- End-to-end master two-point concentration theorem assembling Markov (upper tail),
Paley-Zygmund (lower tail from Proposition 6.1 second-moment bound), and deterministic
sandwich implications (Lemma 5.1):
`P(α ∈ {u - 1, u}) ≥ 1 - (δ + C / E[M]) - E[X]`. -/
theorem two_point_concentration_master (μ : FinProb Ω) (α : Ω → ℤ) (u : ℤ)
    (M X : Ω → ℝ) {δ C : ℝ}
    (hM_nn : ∀ ω, 0 ≤ M ω)
    (hM_pos : 0 < μ.expect M)
    (hM_second : μ.expect (fun ω => (M ω) ^ 2) ≤ (1 + δ) * (μ.expect M) ^ 2 + C * μ.expect M)
    (hX_nn : ∀ ω, 0 ≤ X ω)
    (hLowerSandwich : ∀ ω, 0 < M ω → u - 1 ≤ α ω)
    (hUpperWitness : ∀ ω, u + 1 ≤ α ω → 1 ≤ X ω) :
    1 - (δ + C / μ.expect M) - μ.expect X ≤
      μ.probEvent (fun ω => α ω = u - 1 ∨ α ω = u) := by
  have hlow_ev : μ.probEvent (fun ω => α ω ≤ u - 2) ≤ μ.probEvent (fun ω => M ω = 0) := by
    refine μ.probEvent_mono fun ω hle => ?_
    by_contra hne
    have hgt : 0 < M ω := lt_of_le_of_ne (hM_nn ω) (Ne.symm hne)
    have hge := hLowerSandwich ω hgt
    omega
  have hlow : μ.probEvent (fun ω => α ω ≤ u - 2) ≤ δ + C / μ.expect M :=
    le_trans hlow_ev (μ.prob_eq_zero_of_second_moment_bound hM_nn hM_pos hM_second)
  have hhigh_ev : μ.probEvent (fun ω => u + 1 ≤ α ω) ≤ μ.probEvent (fun ω => 1 ≤ X ω) :=
    μ.probEvent_mono hUpperWitness
  have hhigh : μ.probEvent (fun ω => u + 1 ≤ α ω) ≤ μ.expect X :=
    le_trans hhigh_ev (μ.markov_ge_one hX_nn)
  exact two_point_concentration_pred μ α u hlow hhigh

end TwoPointConcentration

end AlphaGnd
