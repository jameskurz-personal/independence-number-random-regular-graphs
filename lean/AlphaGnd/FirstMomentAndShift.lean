module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# First-Moment Ratios, Second-Order Absence Algebra, Regularity Shift, and Seam Coverage

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 core formalization for *Two-Point Concentration of the Independence
Number of Random Regular Graphs* (Sections 1, 3, 4.3, 5, 7, and 9.2; Theorems 1, 2, and 4).

## Contents
1. **Binomial and falling-factorial first-moment ratio algebra (Section 5)**:
   - Exact identity relating the induced-matching configuration count
     `(n)_{k+r} / ((k - r)! 2^r r!)` to `C(n, k) * (n - k)_r * (k)_r / (2^r r!)`.
   - Exact forbidden-edge decomposition `C(k + r, 2) - r = C(k, 2) + r(k - 1) + C(r, 2)`
     and full first-moment ratio extraction producing `D_k^r / r!`.
   - Exact identity `n B_k = n q^k + 2 D_k` combining the matching sum `e^{D_k}` and
     exterior coverage `e^{-n B_k}` into the threshold potential `Φ(k) = F_0(k) - U(k) - n q^k - D_k`.
2. **Comparison between `G_{n,d}` and `G(n, d/n)` (Section 7.1)**:
   - Exact density shift `p - p_0 = p / n`, complement shift `q_0 - q = p / n`,
     and strict log-rate inequality `-ln(1 - d/(n-1)) > -ln(1 - d/n)`.
3. **Second-order absence polynomial `J(F)` and two-clique invariants (Section 3)**:
   - Exact coefficient identities `c_0 + t = 1` and `(1 - 2p)/(2q) + 1/(2q) = 1` from
     Lemma 3.2, and the exact edge-order averaging identity for `J(F)` from Proposition 3.3.
   - Exact closed forms for the two-clique union differences `ΔE, ΔW, ΔZ, ΔP, ΔJ` at
     overlaps `i = 0` and `i = 1`, yielding the exact `ln R_0` and `ln R_1` polynomials.
4. **Regularity centre displacement and local degree shift (Theorem 2)**:
   - Exact algebraic equivalence `-t z_0^3 / (2 n L_d) = -4 p L_d^2 / (q n a^3)` at
     `z_0 = 2 L_d / a`, `t = p / q`.
   - Quantitative downward displacement theorem `z_* - z_bin ∈ [-Δ_hi / M_lo, -Δ_lo / M_hi]`
     (both from two-sided slope bounds and via the Mean Value Theorem for differentiable `Φ`).
   - Exact degree-shift product identity `U(k) * w_d = ((n - 1) / n) * p * (k - 2)`.
5. **Balanced coupling window (`γ > 3/7`) and all-growing-degree seam coverage (Theorem 4)**:
   - Exact characterization: `1 - 2γ < e < (3γ - 1)/2` is nonempty iff `γ > 3/7`,
     while the present-edge constraint `2(1 - 2γ) < γ` holds iff `γ > 2/5`.
   - Balanced choice `e = γ/3` (`δ = d^{-1/3}`) equalizes both margins to `(7γ - 3)/3`,
     giving `(1/20, 1/20)` at `γ = 9/20`.
   - Full seam coverage of `(0, 1)` by the four overlapping polynomial degree bands with
     explicit positive-width overlaps, plus the complete five-regime discrete partition
     for all `1 ≤ d ≤ n - 2`.
-/

@[expose] public section

namespace AlphaGnd

open Real

/-! ## Section 1: Binomial and Falling-Factorial First-Moment Ratio Algebra -/

/-- Exact falling-factorial split `(n)_{k+r} = (n)_k * (n - k)_r`. -/
theorem descFactorial_split (n k r : ℕ) :
    n.descFactorial (k + r) = n.descFactorial k * (n - k).descFactorial r := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : n - (k + m) = n - k - m := (Nat.sub_sub n k m).symm
    rw [hsub]
    ring

/-- Exact natural-number relation between `(n)_{k+r}` and `C(n, k) * (n - k)_r * (k)_r * (k - r)!`. -/
theorem descFactorial_config_nat (n k r : ℕ) (hr : r ≤ k) :
    n.descFactorial (k + r) =
      n.choose k * (n - k).descFactorial r * k.descFactorial r * (k - r).factorial := by
  rw [descFactorial_split]
  have h1 : n.descFactorial k = k.factorial * n.choose k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 : k.descFactorial r * (k - r).factorial = k.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc,
      ← Nat.choose_mul_factorial_mul_factorial hr]
    ring
  rw [h1, ← h2]
  ring

/-- Exact real configuration-count ratio identity (Section 5, Proposition 5.2):
the number of induced-matching configurations `(n)_{k+r} / ((k - r)! 2^r r!)` factors as
`C(n, k) * ((n - k)_r * (k)_r / (2^r * r!))`. -/
theorem config_count_ratio_eq (n k r : ℕ) (hr : r ≤ k) :
    (n.descFactorial (k + r) : ℝ) /
        (((k - r).factorial : ℝ) * (2 : ℝ) ^ r * (r.factorial : ℝ)) =
      (n.choose k : ℝ) *
        (((n - k).descFactorial r : ℝ) * (k.descFactorial r : ℝ) /
          ((2 : ℝ) ^ r * (r.factorial : ℝ))) := by
  have hfac : ((k - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  have hr_fac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat : (n.descFactorial (k + r) : ℝ) =
      (n.choose k : ℝ) * ((n - k).descFactorial r : ℝ) *
        (k.descFactorial r : ℝ) * ((k - r).factorial : ℝ) := by
    exact_mod_cast descFactorial_config_nat n k r hr
  rw [hnat]
  field_simp [hfac, h2, hr_fac]

/-- Exact identity `2 * C(m, 2) = m * (m - 1)` for all `m : ℕ`. -/
theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

/-- Exact binomial expansion of `C(k + r, 2) = C(k, 2) + k * r + C(r, 2)`. -/
theorem choose_add_two (k r : ℕ) :
    (k + r).choose 2 = k.choose 2 + k * r + r.choose 2 := by
  have h1 : 2 * (k + r).choose 2 = (k + r) * (k + r - 1) := two_mul_choose_two (k + r)
  have h2 : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
  have h3 : 2 * r.choose 2 = r * (r - 1) := two_mul_choose_two r
  cases k with
  | zero => simp
  | succ k' =>
    cases r with
    | zero => simp
    | succ r' =>
      have hk1 : k' + 1 + (r' + 1) - 1 = k' + r' + 1 := by omega
      have hk2 : k' + 1 - 1 = k' := by omega
      have hr2 : r' + 1 - 1 = r' := by omega
      rw [hk1] at h1
      rw [hk2] at h2
      rw [hr2] at h3
      have hmul : (k' + 1 + (r' + 1)) * (k' + r' + 1) =
          (k' + 1) * k' + 2 * ((k' + 1) * (r' + 1)) + (r' + 1) * r' := by ring
      omega

/-- Exact forbidden-edge identity for induced matchings:
`C(k + r, 2) - r = C(k, 2) + r * (k - 1) + C(r, 2)` whenever `1 ≤ k`. -/
theorem strict_forbidden_decomp (k r : ℕ) (hk : 1 ≤ k) :
    (k + r).choose 2 - r = k.choose 2 + r * (k - 1) + r.choose 2 := by
  rw [choose_add_two]
  have hkr : r ≤ k * r := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ k * r := Nat.mul_le_mul_right r hk
  have hsub : k * r - r = r * (k - 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      rw [add_mul, one_mul, Nat.add_sub_cancel, mul_comm]
  omega

/-- Single-configuration matching-parameter `D_k = (1/2) * n * k * p * q^(k - 1)`. -/
noncomputable def regDkNat (n : ℝ) (p q : ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * n * (k : ℝ) * p * q ^ (k - 1)

/-- Single-column coverage failure parameter `B_k = q^k + k * p * q^(k - 1)`. -/
def regBkNat (p q : ℝ) (k : ℕ) : ℝ :=
  q ^ k + (k : ℝ) * p * q ^ (k - 1)

/-- Exact first-moment internal-plus-combinatorial ratio identity (Proposition 5.2):
the ratio of the `r`-matching term to the raw independent-set term `C(n, k) q^{C(k, 2)}`
equals `(((n - k)_r * (k)_r) / (n * k)^r) * q^{C(r, 2)} * (D_k^r / r!)`. -/
theorem first_moment_matching_term_factorization (n k r : ℕ) (p q : ℝ)
    (hn : (n : ℝ) ≠ 0) (hk1 : 1 ≤ k) (hr : r ≤ k) :
    ((n.descFactorial (k + r) : ℝ) /
        (((k - r).factorial : ℝ) * (2 : ℝ) ^ r * (r.factorial : ℝ))) *
      (p ^ r * q ^ ((k + r).choose 2 - r)) =
    ((n.choose k : ℝ) * q ^ (k.choose 2)) *
      ((((n - k).descFactorial r : ℝ) * (k.descFactorial r : ℝ)) / ((n : ℝ) * (k : ℝ)) ^ r) *
      q ^ (r.choose 2) *
      ((regDkNat (n : ℝ) p q k) ^ r / (r.factorial : ℝ)) := by
  rw [config_count_ratio_eq n k r hr, strict_forbidden_decomp k r hk1]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnk : ((n : ℝ) * (k : ℝ)) ^ r ≠ 0 := pow_ne_zero r (mul_ne_zero hn hk0)
  rw [pow_add, pow_add, pow_mul']
  unfold regDkNat
  have hD : ((1 / 2) * (n : ℝ) * (k : ℝ) * p * q ^ (k - 1)) ^ r =
      ((n : ℝ) * (k : ℝ)) ^ r * p ^ r * (q ^ (k - 1)) ^ r / (2 : ℝ) ^ r := by
    rw [show (1 / 2) * (n : ℝ) * (k : ℝ) * p * q ^ (k - 1) =
        ((n : ℝ) * (k : ℝ) * p * q ^ (k - 1)) / 2 by ring]
    rw [div_pow, mul_pow, mul_pow]
  rw [hD]
  field_simp [h2r, hrf, hnk]

/-- Exact exterior-coverage exponent identity (Section 5, eq. (5.2)):
`n * B_k = n * q^k + 2 * D_k`. -/
theorem n_mul_Bk_eq (n p q : ℝ) (k : ℕ) :
    n * regBkNat p q k = n * q ^ k + 2 * regDkNat n p q k := by
  unfold regBkNat regDkNat
  ring

/-- Exact threshold-potential assembly identity:
combining the internal exponent `F_0 - U`, the matching sum `+ D_k`, and the exterior coverage
factor `- n B_k` yields `F_0 - U - n q^k - D_k = Φ(k)`. -/
theorem phi_exponent_assembly (F0 U n p q : ℝ) (k : ℕ) :
    F0 - U + regDkNat n p q k - n * regBkNat p q k =
      F0 - U - n * q ^ k - regDkNat n p q k := by
  rw [n_mul_Bk_eq]
  ring

/-! ## Section 2: Exact Density Comparison Between `G_{n,d}` and `G(n, d/n)` -/

/-- Effective edge density `p = d / (n - 1)` in `G_{n,d}`. -/
noncomputable def pReg (n d : ℝ) : ℝ := d / (n - 1)

/-- Binomial edge density `p_0 = d / n` in `G(n, d/n)`. -/
noncomputable def pBin (n d : ℝ) : ℝ := d / n

/-- Non-edge density `q = 1 - p` in `G_{n,d}`. -/
noncomputable def qReg (n d : ℝ) : ℝ := 1 - pReg n d

/-- Non-edge density `q_0 = 1 - p_0` in `G(n, d/n)`. -/
noncomputable def qBin (n d : ℝ) : ℝ := 1 - pBin n d

/-- Odds parameter `t = p / q` in `G_{n,d}`. -/
noncomputable def tReg (n d : ℝ) : ℝ := pReg n d / qReg n d

/-- Exact density displacement `p - p_0 = p / n` (Section 7.1). -/
theorem pReg_sub_pBin {n d : ℝ} (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) :
    pReg n d - pBin n d = pReg n d / n := by
  unfold pReg pBin
  field_simp [hn0, hn1]
  ring

/-- Exact non-edge displacement `q_0 - q = p / n`. -/
theorem qBin_sub_qReg {n d : ℝ} (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) :
    qBin n d - qReg n d = pReg n d / n := by
  unfold qBin qReg
  have h := pReg_sub_pBin (d := d) hn0 hn1
  linarith

/-- Exact non-edge ratio `q / q_0 = 1 - p / (n * q_0)`. -/
theorem qReg_div_qBin {n d : ℝ} (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) (hq0 : qBin n d ≠ 0) :
    qReg n d / qBin n d = 1 - pReg n d / (n * qBin n d) := by
  have hsub := qBin_sub_qReg (d := d) hn0 hn1
  have hq : qReg n d = qBin n d - pReg n d / n := by linarith
  rw [hq]
  field_simp [hn0, hq0]

/-- Strict non-edge density ordering `0 < q < q_0` for `0 < d < n - 1`. -/
theorem qReg_lt_qBin {n d : ℝ} (hd : 0 < d) (hdn : d < n - 1) :
    0 < qReg n d ∧ qReg n d < qBin n d := by
  have hn1 : 0 < n - 1 := by linarith
  have hn0 : 0 < n := by linarith
  have hq_pos : 0 < qReg n d := by
    unfold qReg pReg
    rw [sub_pos, div_lt_one hn1]
    exact hdn
  have hp_pos : 0 < pReg n d := div_pos hd hn1
  have hsub := qBin_sub_qReg (d := d) (ne_of_gt hn0) (ne_of_gt hn1)
  have hdiff : 0 < pReg n d / n := div_pos hp_pos hn0
  exact ⟨hq_pos, by linarith⟩

/-- Strict absence log-rate ordering `-ln q > -ln q_0` for `0 < d < n - 1`. -/
theorem aBin_lt_aReg {n d : ℝ} (hd : 0 < d) (hdn : d < n - 1) :
    -Real.log (qBin n d) < -Real.log (qReg n d) := by
  obtain ⟨hq_pos, hlt⟩ := qReg_lt_qBin hd hdn
  have hlog : Real.log (qReg n d) < Real.log (qBin n d) := Real.log_lt_log hq_pos hlt
  linarith

/-- Quantitative upper bound on the log-density difference `a - a_0 = ln(q_0 / q) ≤ p / (n * q)`. -/
theorem aReg_sub_aBin_le {n d : ℝ} (hd : 0 < d) (hdn : d < n - 1) :
    (-Real.log (qReg n d)) - (-Real.log (qBin n d)) ≤ pReg n d / (n * qReg n d) := by
  obtain ⟨hq_pos, hlt⟩ := qReg_lt_qBin hd hdn
  have hq0_pos : 0 < qBin n d := lt_trans hq_pos hlt
  have hn1 : 0 < n - 1 := by linarith
  have hn0 : 0 < n := by linarith
  have hlog_eq : (-Real.log (qReg n d)) - (-Real.log (qBin n d)) =
      Real.log (qBin n d / qReg n d) := by
    rw [Real.log_div (ne_of_gt hq0_pos) (ne_of_gt hq_pos)]
    ring
  rw [hlog_eq]
  have hstep := Real.log_le_sub_one_of_pos (div_pos hq0_pos hq_pos)
  have hsub := qBin_sub_qReg (d := d) (ne_of_gt hn0) (ne_of_gt hn1)
  have hrat : qBin n d / qReg n d - 1 = pReg n d / (n * qReg n d) := by
    have hq0 : qBin n d = qReg n d + pReg n d / n := by linarith
    rw [hq0]
    field_simp [ne_of_gt hn0, ne_of_gt hq_pos]
    ring
  linarith

/-! ## Section 3: Second-Order Absence Polynomial `J(F)` and Two-Clique Invariants -/

/-- Exact coefficient identity `c_0 + t = 1` where `c_0 = (1 - 2p) / q` and `t = p / q`
(Section 3.3, Proposition 3.3 proof). -/
theorem c0_add_t_eq_one {p q : ℝ} (hq : q ≠ 0) (hpq : p + q = 1) :
    (1 - 2 * p) / q + p / q = 1 := by
  have h1 : 1 - 2 * p + p = q := by linarith
  rw [← add_div, h1, div_self hq]

/-- Exact `f_v`-coefficient cancellation `(1 - 2p) / (2q) + 1 / (2q) = 1` combining the
linear marginal expansion and the reciprocal correction `(B - T)^{-1}` (Lemma 3.2 proof). -/
theorem denom_fv_coeff_eq_one {p q : ℝ} (hq : q ≠ 0) (hpq : p + q = 1) :
    (1 - 2 * p) / (2 * q) + 1 / (2 * q) = 1 := by
  have h1 : (1 - 2 * p) + 1 = 2 * q := by linarith
  rw [← add_div, h1, div_self (mul_ne_zero two_ne_zero hq)]

/-- Universal second-order absence polynomial `J(F)` from Section 3, eq. (3.2):
`J(F) = (2 + t/2) W + (2 + t) Z + P - E(E - 1)`. -/
noncomputable def JPoly (t E W Z P : ℝ) : ℝ :=
  (2 + t / 2) * W + (2 + t) * Z + P - E * (E - 1)

/-- Exact edge-order averaging collection identity (Proposition 3.3 proof):
averaging `(1 + t/2)(f_u^2 + f_v^2) + f_u f_v + S_u + S_v - 2 E_prefix` over all `E!`
edge orderings gives `(1 + t/2)(W + 2Z) + P/3 + (W + 2P/3) - E(E - 1) = J(F)`. -/
theorem JPoly_order_average_identity (t E W Z P : ℝ) :
    (1 + t / 2) * (W + 2 * Z) + P / 3 + (W + 2 * P / 3) - E * (E - 1) =
      JPoly t E W Z P := by
  unfold JPoly
  ring

/-- Single `k`-clique invariants `(E, W, Z, P)` as polynomials in `k : ℝ`. -/
noncomputable def cliqueE (k : ℝ) : ℝ := k * (k - 1) / 2
noncomputable def cliqueW (k : ℝ) : ℝ := k * (k - 1) * (k - 2) / 2
noncomputable def cliqueZ (k : ℝ) : ℝ := k * (k - 1) * (k - 2) * (k - 3) / 6
noncomputable def cliqueP (k : ℝ) : ℝ := (k * (k - 1) / 2) * (k - 2) ^ 2

/-- Two-`k`-clique union invariants `(E_i, W_i, Z_i, P_i)` intersecting in `i` vertices
(Proposition 3.3(b), eq. (3.11)). -/
noncomputable def twoCliqueE (k i : ℝ) : ℝ :=
  2 * cliqueE k - i * (i - 1) / 2

noncomputable def twoCliqueW (k i : ℝ) : ℝ :=
  let b := k - i
  let c := 2 * k - i - 1
  let h := k - 1
  i * (c * (c - 1) / 2) + 2 * b * (h * (h - 1) / 2)

noncomputable def twoCliqueZ (k i : ℝ) : ℝ :=
  let b := k - i
  let c := 2 * k - i - 1
  let h := k - 1
  i * (c * (c - 1) * (c - 2) / 6) + 2 * b * (h * (h - 1) * (h - 2) / 6)

noncomputable def twoCliqueP (k i : ℝ) : ℝ :=
  let b := k - i
  let c := 2 * k - i - 1
  let h := k - 1
  (i * (i - 1) / 2) * (c - 1) ^ 2 +
    2 * i * b * (c - 1) * (h - 1) +
    2 * (b * (b - 1) / 2) * (h - 1) ^ 2

/-- Difference `ΔJ_i = J(F_i) - 2 J(K_k)` for two `k`-cliques sharing `i` vertices. -/
noncomputable def twoCliqueDeltaJ (t k i : ℝ) : ℝ :=
  JPoly t (twoCliqueE k i) (twoCliqueW k i) (twoCliqueZ k i) (twoCliqueP k i) -
    2 * JPoly t (cliqueE k) (cliqueW k) (cliqueZ k) (cliqueP k)

/-- Exact overlap-`0` invariants: `ΔE_0 = ΔW_0 = ΔZ_0 = ΔP_0 = 0` and `ΔJ_0 = -2 K^2`. -/
theorem twoClique_overlap_zero (t k : ℝ) :
    twoCliqueE k 0 - 2 * cliqueE k = 0 ∧
    twoCliqueW k 0 - 2 * cliqueW k = 0 ∧
    twoCliqueZ k 0 - 2 * cliqueZ k = 0 ∧
    twoCliqueP k 0 - 2 * cliqueP k = 0 ∧
    twoCliqueDeltaJ t k 0 = -2 * (cliqueE k) ^ 2 := by
  unfold twoCliqueDeltaJ JPoly twoCliqueE twoCliqueW twoCliqueZ twoCliqueP
    cliqueE cliqueW cliqueZ cliqueP
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact `ln R_0` leading polynomial (Proposition 3.3(b)):
`-(t/n) ΔW_0 - (t/n^2) ΔJ_0 = 2 t K^2 / n^2`. -/
theorem log_R0_poly_eq (t k n : ℝ) :
    -(t / n) * (twoCliqueW k 0 - 2 * cliqueW k) - (t / n ^ 2) * twoCliqueDeltaJ t k 0 =
      2 * t * (cliqueE k) ^ 2 / n ^ 2 := by
  obtain ⟨_, hW, _, _, hJ⟩ := twoClique_overlap_zero t k
  rw [hW, hJ]
  ring

/-- Exact overlap-`1` invariants: `ΔE_1 = 0`, `ΔW_1 = (k - 1)^2`,
`ΔZ_1 = (k - 1)^2 (k - 2)`, `ΔP_1 = 2 (k - 1)^2 (k - 2)`, and
`ΔJ_1 = -2 K^2 + (k - 1)^2 (2 + t/2 + (4 + t)(k - 2))`. -/
theorem twoClique_overlap_one (t k : ℝ) :
    twoCliqueE k 1 - 2 * cliqueE k = 0 ∧
    twoCliqueW k 1 - 2 * cliqueW k = (k - 1) ^ 2 ∧
    twoCliqueZ k 1 - 2 * cliqueZ k = (k - 1) ^ 2 * (k - 2) ∧
    twoCliqueP k 1 - 2 * cliqueP k = 2 * (k - 1) ^ 2 * (k - 2) ∧
    twoCliqueDeltaJ t k 1 =
      -2 * (cliqueE k) ^ 2 + (k - 1) ^ 2 * (2 + t / 2 + (4 + t) * (k - 2)) := by
  unfold twoCliqueDeltaJ JPoly twoCliqueE twoCliqueW twoCliqueZ twoCliqueP
    cliqueE cliqueW cliqueZ cliqueP
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact `ln R_1` leading polynomial (Proposition 3.3(b)):
`-(t/n) ΔW_1 - (t/n^2) ΔJ_1 = -t h^2 / n + 2 t K^2 / n^2 - (t h^2 / n^2)[2 + t/2 + (4+t)(k-2)]`. -/
theorem log_R1_poly_eq (t k n : ℝ) :
    -(t / n) * (twoCliqueW k 1 - 2 * cliqueW k) - (t / n ^ 2) * twoCliqueDeltaJ t k 1 =
      -(t * (k - 1) ^ 2 / n) + 2 * t * (cliqueE k) ^ 2 / n ^ 2 -
        (t * (k - 1) ^ 2 / n ^ 2) * (2 + t / 2 + (4 + t) * (k - 2)) := by
  obtain ⟨_, hW, _, _, hJ⟩ := twoClique_overlap_one t k
  rw [hW, hJ]
  ring

/-! ## Section 4: Exact Regularity Centre Displacement and Degree Shift (Theorem 2) -/

/-- The regularity penalty `U(z) = t z (z - 1) (z - 2) / (2 n)` from eq. (1.2). -/
noncomputable def regU (t n z : ℝ) : ℝ := t * z * (z - 1) * (z - 2) / (2 * n)

/-- The leading asymptotic centre displacement `-4 p L_d^2 / (q n a^3)` from Theorem 2(a). -/
noncomputable def regShiftAsymp (p q a Ld n : ℝ) : ℝ := -(4 * p * Ld ^ 2) / (q * n * a ^ 3)

/-- Exact algebraic equivalence in Theorem 2(a), eq. (1.3):
substituting `z_0 = 2 L_d / a` and `t = p / q` into `-t z_0^3 / (2 n L_d)` gives
`-4 p L_d^2 / (q n a^3)`. -/
theorem reg_shift_leading_formula {p q a Ld n : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hLd : Ld ≠ 0) (hn : n ≠ 0) :
    -((p / q) * (2 * Ld / a) ^ 3) / (2 * n * Ld) = regShiftAsymp p q a Ld n := by
  unfold regShiftAsymp
  field_simp [hq, ha, hLd, hn]
  ring

/-- Regularity penalty `U(z)` is strictly positive for `t > 0`, `n > 0`, `z > 2`. -/
theorem regU_pos {t n z : ℝ} (ht : 0 < t) (hn : 0 < n) (hz : 2 < z) :
    0 < regU t n z := by
  unfold regU
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z - 1 := by linarith
  have hz2 : 0 < z - 2 := by linarith
  positivity

/-- Local Gumbel degree-threshold width `w_d = (n - 1) q / C(k, 2)` (Theorem 2(c)). -/
noncomputable def gumbelDegreeWidth (n q k : ℝ) : ℝ :=
  (n - 1) * q / (k * (k - 1) / 2)

/-- Exact product identity behind Theorem 2(c)'s degree crossing displacement:
`U(k) * w_d = ((n - 1) / n) * p * (k - 2)` (asymptotically `(1 + o(1)) p k` in degree units). -/
theorem reg_degree_shift_product {n p q k : ℝ}
    (hn : n ≠ 0) (hq : q ≠ 0) (hk0 : k ≠ 0) (hk1 : k - 1 ≠ 0) :
    regU (p / q) n k * gumbelDegreeWidth n q k = ((n - 1) / n) * p * (k - 2) := by
  unfold regU gumbelDegreeWidth
  field_simp [hn, hq, hk0, hk1]

/-- Quantitative downward centre-displacement theorem (Theorem 2(a) mechanism):
if `Φ(z_*) = 0`, `Φ_bin(z_bin) = 0`, the potential gap at `z_bin` satisfies
`-Δ_hi ≤ Φ(z_bin) - Φ_bin(z_bin) ≤ -Δ_lo < 0`, and `Φ` decreases with two-sided slope
bounds `M_lo (y - x) ≤ Φ(x) - Φ(y) ≤ M_hi (y - x)` for `x ≤ y`, then
`z_* < z_bin` and `-Δ_hi / M_lo ≤ z_* - z_bin ≤ -Δ_lo / M_hi`. -/
theorem reg_shift_downward_bounds {Φ Φ_bin : ℝ → ℝ}
    {z_star z_bin Δ_lo Δ_hi M_lo M_hi : ℝ}
    (hstar : Φ z_star = 0)
    (hbin : Φ_bin z_bin = 0)
    (hΔ_pos : 0 < Δ_lo)
    (hM_pos : 0 < M_lo)
    (hM_hi_pos : 0 < M_hi)
    (hgap_lo : -Δ_hi ≤ Φ z_bin - Φ_bin z_bin)
    (hgap_hi : Φ z_bin - Φ_bin z_bin ≤ -Δ_lo)
    (hslope : ∀ x y, x ≤ y → M_lo * (y - x) ≤ Φ x - Φ y ∧ Φ x - Φ y ≤ M_hi * (y - x)) :
    z_star < z_bin ∧
      -(Δ_hi / M_lo) ≤ z_star - z_bin ∧
      z_star - z_bin ≤ -(Δ_lo / M_hi) := by
  have hΦ_bin_le : Φ z_bin ≤ -Δ_lo := by linarith
  have hΦ_bin_ge : -Δ_hi ≤ Φ z_bin := by linarith
  have hlt : z_star < z_bin := by
    by_contra hge
    have hge' : z_bin ≤ z_star := not_lt.mp hge
    have h1 := (hslope z_bin z_star hge').1
    have hnonneg : 0 ≤ M_lo * (z_star - z_bin) := mul_nonneg (le_of_lt hM_pos) (sub_nonneg.mpr hge')
    linarith
  obtain ⟨hsl_lo, hsl_hi⟩ := hslope z_star z_bin (le_of_lt hlt)
  have hdiff_ge : Δ_lo ≤ Φ z_star - Φ z_bin := by linarith
  have hdiff_le : Φ z_star - Φ z_bin ≤ Δ_hi := by linarith
  have hdist_le : z_bin - z_star ≤ Δ_hi / M_lo := by
    rw [le_div_iff₀ hM_pos]
    linarith
  have hdist_ge : Δ_lo / M_hi ≤ z_bin - z_star := by
    rw [div_le_iff₀ hM_hi_pos]
    linarith
  exact ⟨hlt, by linarith, by linarith⟩

/-- Mean Value Theorem corollary: if `Φ` is differentiable on `[a, b]` with derivative
`Φ'(x) ∈ [-M_hi, -M_lo]` (`0 < M_lo ≤ M_hi`), then `Φ` satisfies the two-sided slope
bounds on `[a, b]`. -/
theorem two_sided_slope_of_deriv_bounds {Φ Φ' : ℝ → ℝ} {a b M_lo M_hi : ℝ}
    (hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt Φ (Φ' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, -M_hi ≤ Φ' x ∧ Φ' x ≤ -M_lo) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      M_lo * (y - x) ≤ Φ x - Φ y ∧ Φ x - Φ y ≤ M_hi * (y - x) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn Φ (Set.Icc x y) := by
      intro z hz
      exact (hdiff z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt Φ (Φ' z) z := by
      intro z hz
      exact hdiff z ⟨le_trans hx.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hy.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ Φ' hlt hcont hderiv
    have hc_ab : c ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
    obtain ⟨hlo, hhi⟩ := hbound c hc_ab
    have hdy : 0 < y - x := sub_pos.mpr hlt
    have heq : Φ y - Φ x = Φ' c * (y - x) := by
      rw [hslope]
      field_simp [ne_of_gt hdy]
    constructor
    · nlinarith
    · nlinarith

/-! ## Section 5: Balanced Coupling Window (`γ > 3/7`) and All-Growing-Degree Seam Coverage -/

/-- Exact rational threshold characterization (Remark 4.4):
the exterior-coupling exponent window `1 - 2γ < e < (3γ - 1)/2` is nonempty iff `γ > 3/7`. -/
theorem coupling_window_nonempty_iff (γ : ℝ) :
    (∃ e : ℝ, 1 - 2 * γ < e ∧ e < (3 * γ - 1) / 2) ↔ (3 : ℝ) / 7 < γ := by
  constructor
  · rintro ⟨e, h1, h2⟩
    linarith
  · intro hγ
    refine ⟨γ / 3, by linarith, by linarith⟩

/-- Balanced coupling parameter `e = γ / 3` (`δ = d^{-1/3}`) exactly equalizes both
coupling margins (`n B_k δ` and `n B_k / (d δ^2)`) to `(7γ - 3) / 3`. -/
theorem balanced_coupling_margins_eq (γ : ℝ) :
    let e := γ / 3
    e - (1 - 2 * γ) = (7 * γ - 3) / 3 ∧
    (γ - 2 * e) - (1 - 2 * γ) = (7 * γ - 3) / 3 := by
  constructor <;> ring

/-- Both balanced coupling margins are strictly positive iff `γ > 3/7`. -/
theorem balanced_coupling_margins_pos_iff (γ : ℝ) :
    let e := γ / 3
    (0 < e - (1 - 2 * γ) ∧ 0 < (γ - 2 * e) - (1 - 2 * γ)) ↔ (3 : ℝ) / 7 < γ := by
  dsimp only
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro hγ
    constructor <;> linarith

/-- Benchmark at `d = n^{9/20}` (Section 4.2): `δ = d^{-1/3} = n^{-3/20}` gives exact
symmetric margins `(1/20, 1/20)`. -/
theorem balanced_coupling_benchmark_9_20 :
    let γ : ℝ := 9 / 20
    let e : ℝ := γ / 3
    e = 3 / 20 ∧
    e - (1 - 2 * γ) = 1 / 20 ∧
    (γ - 2 * e) - (1 - 2 * γ) = 1 / 20 := by
  norm_num

/-- Exact present-edge constraint `(r')^2 / d → 0` (Lemma 3.4 / Remark 4.4):
`2(1 - 2γ) < γ` holds iff `γ > 2/5`, which is strictly weaker than `γ > 3/7`. -/
theorem present_edge_threshold_iff (γ : ℝ) :
    2 * (1 - 2 * γ) < γ ↔ (2 : ℝ) / 5 < γ := by
  constructor <;> intro h <;> linarith

theorem coupling_threshold_gt_present_edge : (2 : ℝ) / 5 < (3 : ℝ) / 7 := by
  norm_num

/-- Complete seam coverage of all polynomial exponents `γ ∈ (0, 1)` (Section 9.2, Theorem 4):
the four bands
1. Sparse: `0 < γ ≤ 1/4`
2. Lower polynomial (`ε = 1/50`): `1/5 + 1/50 ≤ γ ≤ 1/3 - 1/50`
3. Intermediate truncated BH (`ε = 1/40`): `1/4 + 1/40 ≤ γ ≤ 1/2 - 1/40`
4. Dense induced matchings (`ε = 1/100`): `3/7 + 1/100 ≤ γ < 1`
cover every `γ ∈ (0, 1)`, and every adjacent pair overlaps with strictly positive width. -/
theorem all_growing_degree_exponent_seam_coverage :
    (∀ γ : ℝ, 0 < γ → γ < 1 →
      γ ≤ 1 / 4 ∨
      (1 / 5 + 1 / 50 ≤ γ ∧ γ ≤ 1 / 3 - 1 / 50) ∨
      (1 / 4 + 1 / 40 ≤ γ ∧ γ ≤ 1 / 2 - 1 / 40) ∨
      (3 / 7 + 1 / 100 ≤ γ)) ∧
    (1 / 5 + 1 / 50 < (1 : ℝ) / 4) ∧
    (1 / 4 + 1 / 40 < (1 : ℝ) / 3 - 1 / 50) ∧
    (3 / 7 + 1 / 100 < (1 : ℝ) / 2 - 1 / 40) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro γ h0 h1
  by_cases hA : γ ≤ 1 / 4
  · exact Or.inl hA
  · by_cases hB : γ ≤ 31 / 100
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · by_cases hC : γ ≤ 9 / 20
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Complete discrete five-regime partition across all growing degrees `1 ≤ d ≤ n - 2`
(Section 9.2, Theorem 4): for every `n ≥ 3`, `η ∈ (0, 1/2)`, and `d ∈ [1, n - 2]`,
`d` lies in one of the five explicit regimes (sparse, lower polynomial, intermediate,
dense, or ultra-dense `1 ≤ n - 1 - d < η * n`). -/
theorem all_growing_degree_discrete_partition {n d η : ℝ}
    (h1 : 1 ≤ d) (hd : d ≤ n - 2) :
    (1 ≤ d ∧ d ≤ n ^ ((1 : ℝ) / 4)) ∨
    (n ^ ((1 : ℝ) / 4) < d ∧ d ≤ n ^ ((31 : ℝ) / 100)) ∨
    (n ^ ((31 : ℝ) / 100) < d ∧ d ≤ n ^ ((9 : ℝ) / 20)) ∨
    (n ^ ((9 : ℝ) / 20) < d ∧ d ≤ (1 - η) * n) ∨
    (1 ≤ n - 1 - d ∧ n - 1 - d < η * n) := by
  by_cases hA : d ≤ n ^ ((1 : ℝ) / 4)
  · exact Or.inl ⟨h1, hA⟩
  · by_cases hB : d ≤ n ^ ((31 : ℝ) / 100)
    · exact Or.inr (Or.inl ⟨lt_of_not_ge hA, hB⟩)
    · by_cases hC : d ≤ n ^ ((9 : ℝ) / 20)
      · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge hB, hC⟩))
      · by_cases hD : d ≤ (1 - η) * n
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge hC, hD⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, ?_⟩)))
          have hgt : (1 - η) * n < d := lt_of_not_ge hD
          linarith

end AlphaGnd
