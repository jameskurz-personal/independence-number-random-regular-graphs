module

public import AlphaGnd.FirstMomentAndShift
public import AlphaGnd.TruncationAndSecondMoment
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Poisson/Gumbel Crossing Laws, Complement Duality, Ultra-Dense Theorem U, and Finite Checks

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 core formalization for *Two-Point Concentration of the Independence
Number of Random Regular Graphs* (Sections 1.3, 7.2, and 8; Theorems 1(b), 2(c), and 3).

## Contents
1. **Poisson critical-window and Gumbel crossing-threshold algebra (Theorems 1(b) & 2(c))**:
   - Exact Poisson crossing probabilities `e^{-λ}` and `1 - e^{-λ}`, strict monotonicity,
     and exact Gumbel CDF `exp(-exp(-t))` and survival `1 - exp(-exp(-ξ))` identities.
   - Exact quantile inversion `exp(-exp(-t)) = y ↔ t = -ln(-ln y)` for `y ∈ (0, 1)`.
   - Exact global `e^{-1}`-Lipschitz constant of the Gumbel CDF and survival curve
     (derived from `u e^{-u} ≤ e^{-1}` and the Mean Value Theorem).
   - Uniqueness and existence of crossing roots for strictly decreasing continuous potentials
     `Φ` (via the Intermediate Value Theorem).
   - Finite-probability critical-window transfer from `P(M_k^* = 0) ≈ e^{-λ}` and two-point
     concentration to `|P(α = k - 1) - e^{-λ}| ≤ ε₀ + ε₁ + ε₂` and
     `|P(α = k) - (1 - e^{-λ})| ≤ ε₀ + ε₁ + ε₂`.
2. **Exact complement-graph duality and ultra-dense Theorem U core (Section 8, Theorem 3)**:
   - Exact simple-graph duality `IsIndepSet G S ↔ IsCliqueSet Gᶜ S` and `α(G) = ω(Gᶜ)`.
   - Exact complement degree `deg_{Gᶜ}(v) = n - 1 - deg_G(v)`, regularity equivalence
     `G.IsRegularOfDegree d ↔ Gᶜ.IsRegularOfDegree (n - 1 - d)`, and even-sum parity
     `Even (n * d) ↔ Even (n * (n - 1 - d))`.
   - Deterministic boundary theorem `d̄ = 1 ⟹ ω(Gᶜ) = 2` and `α(G) = 2` (Theorem 3(a)).
   - Pure natural-number binomial power inequality `C(n, i)^s ≥ C(n, s)^i` (`1 ≤ i ≤ s ≤ n`),
     yielding exact **Inequality (U1)**:
     `ln μ_i ≥ (i / s) ln μ_s + b i (s - i) / 2` (Theorem 3(b), eq. (8.1)).
   - Exact **Upper-Bound Drop**: `Δ_j - Δ_{j+1} ≥ b` and
     `ln μ_{u+1} ≤ 2 √b - (3/2) b` whenever `u ≥ 2` and `ln μ_u ≤ √b`.
   - Exact **Theorem U(c) Convexity & Negative `b`-Exponent Bound**:
     for any overlap partition `∑ i_a = w` with `i_a ≤ k - 1`,
     `-w(k - 1)/2 + ∑ C(i_a, 2) ≤ -w(k - w)/2` (`2 ≤ w ≤ k - 1`) and `≤ -(k - 1)` (`w = k`).
3. **Kernel-verified finite regular-graph sanity checks (pure `decide`, zero `native_decide`)**:
   - Concrete regular graphs `C_5` (2-regular, `n = 5`), `K_{3,3}` (3-regular, `n = 6`),
     and `K_6 - M` (4-regular, `n = 6`, `d̄ = 1`), verifying regularity, exact `α(G) = ω(Gᶜ)`,
     and an explicit relaxed induced-matching witness on `C_5`.

## Honest Scope Declaration
This Lean 4.37.0 library (`AlphaGnd`) formally verifies in the Lean kernel (standard axioms
`[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`):
- **Verified in Lean 4**:
  - `AlphaGnd.FirstMomentAndShift`: exact binomial/falling-factorial configuration-count
    ratios, forbidden-edge decomposition, matching-sum and exterior-coverage assembly into
    `Φ(k)`, exact `G_{n,d}` vs `G(n, d/n)` density and log-rate shifts, edge-order averaging
    identity for `J(F)`, exact two-clique overlap invariants (`ΔW, ΔZ, ΔP, ΔJ`) and `ln R_0`,
    `ln R_1` polynomials, regularity centre-displacement formula `-4 p L_d^2 / (q n a^3)`,
    quantitative MVT downward-shift theorem, exact degree-shift product `U(k) w_d`, balanced
    coupling window `γ > 3/7` (`δ = d^{-1/3}`), and complete all-growing-degree seam coverage.
  - `AlphaGnd.TruncationAndSecondMoment`: exact two-line truncation repair (`r ≤ ⌊k/L_n^3⌋`),
    unrestricted vs strict forbidden-pair forward differences, hump-polynomial sign analysis,
    repaired threshold well-posedness, Range-3 overlap-ratio algebraic factorization and
    `(j/l)^l ≤ e^{j/e}` bound, finite probability spaces (`FinProb`) with Markov,
    Cauchy-Schwarz, Paley-Zygmund, and second-moment zero-probability bounds, the complete
    deterministic induced-matching sandwich (Lemma 5.1(i)-(ii)) for all finite simple graphs,
    and exact one-point / two-point concentration deductions.
  - `AlphaGnd.PoissonGumbelAndUltraDense`: Poisson `e^{-λ}` and Gumbel `exp(-exp(-t))`
    crossing-threshold algebra, global `e^{-1}`-Lipschitz bound, IVT root uniqueness,
    critical-window probability transfer, exact complement-graph duality (`α(G) = ω(Gᶜ)`,
    complement degree and parity, `d̄ = 1 ⟹ α = 2`), exact ultra-dense binomial power
    inequality, Inequality (U1), upper-bound drop `ln μ_{u+1} ≤ 2√b - (3/2)b`, Theorem U(c)
    overlap-partition convexity bound, and pure-kernel (`decide`) finite regular-graph checks.
- **Paper-only (not formalized in Lean 4)**:
  - Asymptotic degree-sequence enumeration input (Liebenau-Wormald, Section 2),
  - Asymptotic switching estimates, codegree concentration, and error-term `O(·)` / `o(·)`
    bounds for the conditional exchange identity (Section 3) and present-edge probabilities
    (Lemma 3.4, Lemma 8.1),
  - Column-sum truncation and two-sided Bernoulli rejection-sampling coupling for exterior
    coverage (Section 4),
  - Asymptotic Poisson factorial-moment convergence `E[(Z_k)_v] → λ^v` (Sections 6.2 & 8),
  - Companion sparse, lower-polynomial, and intermediate switching/configuration-model
    arguments cited in Theorem 4.
-/

@[expose] public section

namespace AlphaGnd

open Real Finset BigOperators

/-! ## Section 1: Poisson and Gumbel Crossing-Threshold Algebra -/

/-- Poisson zero-count crossing probability `e^{-λ}` (Theorem 1(b), Theorem 3(c)). -/
noncomputable def poissonZeroProb (lam : ℝ) : ℝ := Real.exp (-lam)

/-- Poisson positive-count crossing probability `1 - e^{-λ}`. -/
noncomputable def poissonPosProb (lam : ℝ) : ℝ := 1 - Real.exp (-lam)

/-- Standard Gumbel CDF `exp(-exp(-t))`. -/
noncomputable def gumbelCDF (t : ℝ) : ℝ := Real.exp (-Real.exp (-t))

/-- Local Gumbel upper-tail survival probability `1 - exp(-exp(-ξ))` (Theorem 2(c)). -/
noncomputable def gumbelSurvival (ξ : ℝ) : ℝ := 1 - Real.exp (-Real.exp (-ξ))

theorem poissonZeroProb_add_pos (lam : ℝ) :
    poissonZeroProb lam + poissonPosProb lam = 1 := by
  unfold poissonZeroProb poissonPosProb
  ring

theorem poissonZeroProb_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    0 < poissonZeroProb lam ∧ poissonZeroProb lam < 1 := by
  unfold poissonZeroProb
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith

theorem poissonZeroProb_strictAnti : StrictAnti poissonZeroProb := by
  intro x y hxy
  unfold poissonZeroProb
  exact Real.exp_lt_exp.mpr (neg_lt_neg hxy)

/-- Exact Theorem 2(c) bridge: substituting `λ = e^{-ξ}` into the Poisson window law
gives the local Gumbel degree-threshold curve `1 - exp(-exp(-ξ))`. -/
theorem gumbel_survival_eq_poisson_pos (ξ : ℝ) :
    gumbelSurvival ξ = poissonPosProb (Real.exp (-ξ)) := rfl

theorem gumbelCDF_mem_Ioo (t : ℝ) :
    0 < gumbelCDF t ∧ gumbelCDF t < 1 := by
  unfold gumbelCDF
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith [Real.exp_pos (-t)]

theorem gumbelCDF_zero : gumbelCDF 0 = Real.exp (-1) := by
  unfold gumbelCDF
  simp

theorem gumbelCDF_strictMono : StrictMono gumbelCDF := by
  intro x y hxy
  unfold gumbelCDF
  exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hxy)))

theorem gumbelSurvival_strictAnti : StrictAnti gumbelSurvival := by
  intro x y hxy
  unfold gumbelSurvival
  have h := gumbelCDF_strictMono hxy
  unfold gumbelCDF at h
  linarith

/-- Exact Gumbel quantile inversion: for `y ∈ (0, 1)`,
`exp(-exp(-t)) = y ↔ t = -ln(-ln y)`. -/
theorem gumbelCDF_eq_iff (t : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    gumbelCDF t = y ↔ t = -Real.log (-Real.log y) := by
  unfold gumbelCDF
  have hlogy_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have hneg_pos : 0 < -Real.log y := neg_pos.mpr hlogy_neg
  constructor
  · intro h
    have h1 : -Real.exp (-t) = Real.log y := by
      rw [← h, Real.log_exp]
    have h2 : Real.exp (-t) = -Real.log y := by linarith
    have h3 : -t = Real.log (-Real.log y) := by
      rw [← h2, Real.log_exp]
    linarith
  · intro ht
    rw [ht, neg_neg, Real.exp_log hneg_pos, neg_neg, Real.exp_log hy0]

/-- Elementary inequality `u * exp(-u) ≤ exp(-1)` for all `u : ℝ`. -/
theorem mul_exp_neg_le_exp_neg_one (u : ℝ) :
    u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (u - 1)
  have hu : u ≤ Real.exp (u - 1) := by linarith
  have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  calc u * Real.exp (-u)
      ≤ Real.exp (u - 1) * Real.exp (-u) := mul_le_mul_of_nonneg_right hu (le_of_lt hpos)
    _ = Real.exp ((u - 1) + (-u)) := (Real.exp_add _ _).symm
    _ = Real.exp (-1) := by ring_nf

/-- Exact derivative of the Gumbel CDF:
`(d/dt) exp(-exp(-t)) = exp(-t) * exp(-exp(-t))`. -/
theorem hasDerivAt_gumbelCDF (t : ℝ) :
    HasDerivAt gumbelCDF (Real.exp (-t) * Real.exp (-Real.exp (-t))) t := by
  unfold gumbelCDF
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
    h1.exp
  have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-t) * (-1))) t :=
    h2.neg
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (-Real.exp (-x)))
      (Real.exp (-Real.exp (-t)) * (-(Real.exp (-t) * (-1)))) t :=
    h3.exp
  convert h4 using 1
  ring

/-- Global `e^{-1}`-Lipschitz continuity of the Gumbel CDF:
`|exp(-exp(-x)) - exp(-exp(-y))| ≤ exp(-1) * |x - y|`. -/
theorem gumbelCDF_lipschitz (x y : ℝ) :
    |gumbelCDF x - gumbelCDF y| ≤ Real.exp (-1) * |x - y| := by
  have hstep : ∀ a b : ℝ, a ≤ b → gumbelCDF b - gumbelCDF a ≤ Real.exp (-1) * (b - a) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn gumbelCDF (Set.Icc a b) := fun z _ =>
        (hasDerivAt_gumbelCDF z).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Set.Ioo a b,
          HasDerivAt gumbelCDF (Real.exp (-z) * Real.exp (-Real.exp (-z))) z :=
        fun z _ => hasDerivAt_gumbelCDF z
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gumbelCDF _ hlt hcont hderiv
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : gumbelCDF b - gumbelCDF a =
          (Real.exp (-c) * Real.exp (-Real.exp (-c))) * (b - a) := by
        rw [hslope]
        field_simp [ne_of_gt hba]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_exp_neg_le_exp_neg_one (Real.exp (-c))) (le_of_lt hba)
  rcases le_total x y with hxy | hyx
  · have hmono : gumbelCDF x ≤ gumbelCDF y := gumbelCDF_strictMono.monotone hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hstep x y hxy
  · have hmono : gumbelCDF y ≤ gumbelCDF x := gumbelCDF_strictMono.monotone hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep y x hyx

/-- Global `e^{-1}`-Lipschitz continuity of the local Gumbel survival curve (Theorem 2(c)). -/
theorem gumbelSurvival_lipschitz (x y : ℝ) :
    |gumbelSurvival x - gumbelSurvival y| ≤ Real.exp (-1) * |x - y| := by
  have hdiff : gumbelSurvival x - gumbelSurvival y = -(gumbelCDF x - gumbelCDF y) := by
    unfold gumbelSurvival gumbelCDF
    ring
  rw [hdiff, abs_neg]
  exact gumbelCDF_lipschitz x y

/-- Uniqueness of any crossing point `Φ(z) = c` for a strictly decreasing potential `Φ`. -/
theorem unique_crossing_of_strictAnti {Φ : ℝ → ℝ} {S : Set ℝ}
    (hanti : StrictAntiOn Φ S) {z₁ z₂ c : ℝ}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (h1 : Φ z₁ = c) (h2 : Φ z₂ = c) :
    z₁ = z₂ := by
  rcases lt_trichotomy z₁ z₂ with hlt | heq | hgt
  · exact absurd (h1.trans h2.symm) (ne_of_gt (hanti hz₁ hz₂ hlt))
  · exact heq
  · exact absurd (h2.trans h1.symm) (ne_of_gt (hanti hz₂ hz₁ hgt))

/-- Existence and uniqueness of the threshold root `Φ(z_*) = 0` on `[a, b]` whenever
`Φ` is continuous and strictly decreasing on `[a, b]` with `Φ(a) > 0 > Φ(b)`. -/
theorem exists_unique_zero_of_strictAnti_continuous {Φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn Φ (Set.Icc a b))
    (hanti : StrictAntiOn Φ (Set.Icc a b))
    (ha : 0 < Φ a) (hb : Φ b < 0) :
    ∃! z : ℝ, z ∈ Set.Icc a b ∧ Φ z = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (Φ b) (Φ a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨z, hz_mem, hz_zero⟩ := intermediate_value_Icc' hab hcont hmem
  refine ⟨z, ⟨hz_mem, hz_zero⟩, ?_⟩
  rintro z' ⟨hz'_mem, hz'_zero⟩
  exact unique_crossing_of_strictAnti hanti hz'_mem hz_mem hz'_zero hz_zero

/-- Critical-window probability transfer (Theorem 1(b) & Theorem 3(c) deduction):
from two-point concentration `P(α ∈ {k - 1, k}) ≥ 1 - ε₀`, lower sandwich `M > 0 → α ≥ k`,
relaxed-minus-strict gap `P(α ≥ k ∧ M = 0) ≤ ε₁`, and Poisson zero-count proximity
`|P(M = 0) - e^{-λ}| ≤ ε₂`, deduce both
`|P(α = k - 1) - e^{-λ}| ≤ ε₀ + ε₁ + ε₂` and `|P(α = k) - (1 - e^{-λ})| ≤ ε₀ + ε₁ + ε₂`. -/
theorem poisson_window_prob_transfer {Ω : Type*} [Fintype Ω]
    (μ : FinProb Ω) (α : Ω → ℤ) (M : Ω → ℝ) (k : ℤ) {lam ε₀ ε₁ ε₂ : ℝ}
    (hM_nn : ∀ ω, 0 ≤ M ω)
    (htwo : 1 - ε₀ ≤ μ.probEvent (fun ω => α ω = k - 1 ∨ α ω = k))
    (hLower : ∀ ω, 0 < M ω → k ≤ α ω)
    (hGap : μ.probEvent (fun ω => k ≤ α ω ∧ M ω = 0) ≤ ε₁)
    (hPois : |μ.probEvent (fun ω => M ω = 0) - poissonZeroProb lam| ≤ ε₂) :
    |μ.probEvent (fun ω => α ω = k - 1) - poissonZeroProb lam| ≤ ε₀ + ε₁ + ε₂ ∧
    |μ.probEvent (fun ω => α ω = k) - poissonPosProb lam| ≤ ε₀ + ε₁ + ε₂ := by
  have hbad : μ.probEvent (fun ω => ¬ (α ω = k - 1 ∨ α ω = k)) ≤ ε₀ := by
    rw [μ.probEvent_compl]
    linarith
  have hα_km1_le : μ.probEvent (fun ω => α ω = k - 1) ≤ μ.probEvent (fun ω => M ω = 0) := by
    refine μ.probEvent_mono fun ω h => ?_
    by_contra hne
    have hgt : 0 < M ω := lt_of_le_of_ne (hM_nn ω) (Ne.symm hne)
    have hge := hLower ω hgt
    omega
  have hM0_le : μ.probEvent (fun ω => M ω = 0) ≤
      μ.probEvent (fun ω => α ω = k - 1) +
        μ.probEvent (fun ω => k ≤ α ω ∧ M ω = 0) +
        μ.probEvent (fun ω => ¬ (α ω = k - 1 ∨ α ω = k)) := by
    have hsub : μ.probEvent (fun ω => M ω = 0) ≤
        μ.probEvent (fun ω => (α ω = k - 1 ∨ (k ≤ α ω ∧ M ω = 0)) ∨
          ¬ (α ω = k - 1 ∨ α ω = k)) := by
      refine μ.probEvent_mono fun ω hM0 => ?_
      by_cases h1 : α ω = k - 1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : α ω = k
        · exact Or.inl (Or.inr ⟨by omega, hM0⟩)
        · exact Or.inr (by tauto)
    have hu1 := μ.probEvent_union_le
      (fun ω => α ω = k - 1 ∨ (k ≤ α ω ∧ M ω = 0))
      (fun ω => ¬ (α ω = k - 1 ∨ α ω = k))
    have hu2 := μ.probEvent_union_le
      (fun ω => α ω = k - 1)
      (fun ω => k ≤ α ω ∧ M ω = 0)
    linarith
  have hdisj_sum : μ.probEvent (fun ω => α ω = k - 1 ∨ α ω = k) =
      μ.probEvent (fun ω => α ω = k - 1) + μ.probEvent (fun ω => α ω = k) := by
    unfold FinProb.probEvent
    classical
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> dsimp only at * <;> first | omega | tauto | ring
  have htot_le : μ.probEvent (fun ω => α ω = k - 1) + μ.probEvent (fun ω => α ω = k) ≤ 1 := by
    rw [← hdisj_sum]
    exact μ.probEvent_le_one _
  have htot_ge : 1 - ε₀ ≤ μ.probEvent (fun ω => α ω = k - 1) + μ.probEvent (fun ω => α ω = k) := by
    rwa [← hdisj_sum]
  have hε0_nn : 0 ≤ ε₀ := le_trans (μ.probEvent_nonneg _) hbad
  have hε1_nn : 0 ≤ ε₁ := le_trans (μ.probEvent_nonneg _) hGap
  have hPois_lo : poissonZeroProb lam - ε₂ ≤ μ.probEvent (fun ω => M ω = 0) :=
    by linarith [(abs_le.mp hPois).1]
  have hPois_hi : μ.probEvent (fun ω => M ω = 0) ≤ poissonZeroProb lam + ε₂ :=
    by linarith [(abs_le.mp hPois).2]
  have h1 : |μ.probEvent (fun ω => α ω = k - 1) - poissonZeroProb lam| ≤ ε₀ + ε₁ + ε₂ := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : |μ.probEvent (fun ω => α ω = k) - poissonPosProb lam| ≤ ε₀ + ε₁ + ε₂ := by
    unfold poissonPosProb
    have hpos_def : poissonZeroProb lam = Real.exp (-lam) := rfl
    rw [← hpos_def, abs_le]
    constructor <;> linarith
  exact ⟨h1, h2⟩

/-! ## Section 2: Complement-Graph Duality and Ultra-Dense Theorem U Core (Section 8) -/

section ComplementDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite vertex subset `S` is a clique in `G` if every pair of distinct vertices is adjacent. -/
def IsCliqueSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

instance instDecidableIsCliqueSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsCliqueSet G S) := by
  unfold IsCliqueSet
  infer_instance

/-- Clique number `ω(G)` of a finite simple graph `G`. -/
def omega (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ.powerset.filter (IsCliqueSet G)).image Finset.card).max.getD 0

theorem card_le_omega_of_isCliqueSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsCliqueSet G S) : S.card ≤ omega G := by
  unfold omega
  have hmem : S.card ∈ (Finset.univ.powerset.filter (IsCliqueSet G)).image Finset.card := by
    refine Finset.mem_image.mpr ⟨S, ?_, rfl⟩
    simp [hS]
  have hle := Finset.le_max hmem
  cases hmax : ((Finset.univ.powerset.filter (IsCliqueSet G)).image Finset.card).max with
  | bot =>
    rw [hmax] at hle
    exact absurd hle (by simp)
  | coe m =>
    rw [hmax] at hle
    exact WithBot.coe_le_coe.mp hle

theorem exists_isCliqueSet_card_omega (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, IsCliqueSet G S ∧ S.card = omega G := by
  unfold omega
  have hne : ((Finset.univ.powerset.filter (IsCliqueSet G)).image Finset.card).Nonempty := by
    refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
    simp [IsCliqueSet]
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm]
  have hmem := Finset.mem_of_max hm
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

omit [Fintype V] [DecidableEq V] in
/-- Exact complement duality for subsets: `S` is independent in `G` iff `S` is a clique in `Gᶜ`. -/
theorem isIndepSet_iff_isCliqueSet_compl (G : SimpleGraph V) (S : Finset V) :
    IsIndepSet G S ↔ IsCliqueSet Gᶜ S := by
  constructor
  · intro h u hu v hv hne
    exact ⟨hne, h u hu v hv⟩
  · intro h u hu v hv hadj
    exact (h u hu v hv hadj.ne).2 hadj

/-- Exact complement duality for independence and clique numbers: `α(G) = ω(Gᶜ)`
(Section 8, Theorem 3 foundation). -/
theorem alpha_eq_omega_compl (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    alpha G = omega Gᶜ := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isIndepSet_card_alpha G
    rw [← hcard]
    exact card_le_omega_of_isCliqueSet ((isIndepSet_iff_isCliqueSet_compl G S).mp hS)
  · obtain ⟨S, hS, hcard⟩ := exists_isCliqueSet_card_omega Gᶜ
    rw [← hcard]
    exact card_le_alpha_of_isIndepSet ((isIndepSet_iff_isCliqueSet_compl G S).mpr hS)

/-- Exact complement degree identity: `deg_{Gᶜ}(v) = |V| - 1 - deg_G(v)`. -/
theorem degree_compl_eq (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    Gᶜ.degree v = Fintype.card V - 1 - G.degree v := by
  have hpart : (Gᶜ.neighborFinset v) ∪ (G.neighborFinset v) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
      and_true, SimpleGraph.compl_adj]
    by_cases hvw : v = w
    · subst hvw
      simp
    · by_cases hadj : G.Adj v w
      · simp [hvw, hadj, Ne.symm hvw]
      · simp [hvw, hadj, Ne.symm hvw]
  have hdisj : Disjoint (Gᶜ.neighborFinset v) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (SimpleGraph.mem_neighborFinset Gᶜ v w).mp hw1
    have h2 := (SimpleGraph.mem_neighborFinset G v w).mp hw2
    exact h1.2 h2
  have hcard : (Gᶜ.neighborFinset v).card + (G.neighborFinset v).card =
      (Finset.univ.erase v).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  change (Gᶜ.neighborFinset v).card = Fintype.card V - 1 - (G.neighborFinset v).card
  omega

/-- Exact complement regularity equivalence:
for `d ≤ |V| - 1`, `G` is `d`-regular iff `Gᶜ` is `(|V| - 1 - d)`-regular. -/
theorem isRegular_compl_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    {d : ℕ} (hd : d ≤ Fintype.card V - 1) :
    G.IsRegularOfDegree d ↔ Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - d) := by
  constructor
  · intro h v
    rw [degree_compl_eq, h v]
  · intro h v
    have hdeg := degree_compl_eq G v
    have hreg := h v
    have hle : G.degree v ≤ Fintype.card V - 1 := by
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hw
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ w⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
      exact hcard
    omega

/-- Exact degree-sum parity equivalence (Section 1.3):
for `d ≤ n - 1`, `n * d` is even iff `n * (n - 1 - d)` is even. -/
theorem even_mul_compl_deg_iff {n d : ℕ} (hd : d ≤ n - 1) :
    Even (n * d) ↔ Even (n * (n - 1 - d)) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at hd ⊢
    have hprod : Even ((m + 1) * m) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
      · exact ⟨(k + 1) * m, by rw [hk]; ring⟩
    have hsum : (m + 1) * d + (m + 1) * (m - d) = (m + 1) * m := by
      rw [← mul_add, Nat.add_sub_cancel' hd]
    constructor
    · intro h
      rcases hprod with ⟨a, ha⟩
      rcases h with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩
      omega
    · intro h
      rcases hprod with ⟨a, ha⟩
      rcases h with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩
      omega

/-- Deterministic ultra-dense boundary (Theorem 3(a), `d̄ = 1`):
if `Gᶜ` is `1`-regular (a perfect matching) on `|V| ≥ 2` vertices, then `ω(Gᶜ) = 2`
and consequently `α(G) = 2` deterministically. -/
theorem dbar_one_omega_and_alpha_eq_two (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hcard : 2 ≤ Fintype.card V) (hreg : Gᶜ.IsRegularOfDegree 1) :
    omega Gᶜ = 2 ∧ alpha G = 2 := by
  have hω : omega Gᶜ = 2 := by
    apply le_antisymm
    · obtain ⟨S, hS, hScard⟩ := exists_isCliqueSet_card_omega Gᶜ
      rw [← hScard]
      by_contra hgt
      have hge3 : 3 ≤ S.card := by omega
      obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hsub : S.erase u ⊆ Gᶜ.neighborFinset u := by
        intro w hw
        obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw
        exact (SimpleGraph.mem_neighborFinset Gᶜ u w).mpr (hS u huS w hwS (Ne.symm hne))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem huS] at hle
      have hdeg : (Gᶜ.neighborFinset u).card = 1 := hreg u
      omega
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := hne
      have hdeg : (Gᶜ.neighborFinset v).card = 1 := hreg v
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Gᶜ.neighborFinset v).card)
      have hadj : Gᶜ.Adj v w := (SimpleGraph.mem_neighborFinset Gᶜ v w).mp hw
      have hne_vw : v ≠ w := hadj.ne
      have hclq : IsCliqueSet Gᶜ ({v, w} : Finset V) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact absurd rfl hxy
          · rcases Finset.mem_singleton.mp hy1 with rfl; exact hadj
        · rcases Finset.mem_singleton.mp hx1 with rfl
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact hadj.symm
          · rcases Finset.mem_singleton.mp hy1 with rfl; exact absurd rfl hxy
      have hle := card_le_omega_of_isCliqueSet hclq
      rw [Finset.card_pair hne_vw] at hle
      exact hle
  exact ⟨hω, by rw [alpha_eq_omega_compl, hω]⟩

end ComplementDuality

/-! ## Section 3: Ultra-Dense Theorem U(b)-(c) Algebraic Core -/

/-- Elementary factorial bound `j! ≤ (j + 1)^j`. -/
theorem factorial_le_succ_pow (j : ℕ) : j.factorial ≤ (j + 1) ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    exact Nat.mul_le_mul (by omega) (le_trans ih hpow)

/-- Falling-factorial lower bound `(n - j)^j ≤ (n)_j`. -/
theorem sub_pow_le_descFactorial (n j : ℕ) : (n - j) ^ j ≤ n.descFactorial j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hstep : (n - (m + 1)) ^ m ≤ (n - m) ^ m := Nat.pow_le_pow_left (by omega) m
    have hmul : (n - (m + 1)) * (n - (m + 1)) ^ m ≤ (n - m) * n.descFactorial m :=
      Nat.mul_le_mul (by omega) (le_trans hstep ih)
    simpa [mul_comm] using hmul

/-- One-step discrete binomial power inequality:
for all `n, j : ℕ`, `C(n, j)^(j + 1) ≥ C(n, j + 1)^j`. -/
theorem choose_pow_succ_ge (n j : ℕ) :
    (n.choose (j + 1)) ^ j ≤ (n.choose j) ^ (j + 1) := by
  have hpos : 0 < (j + 1) ^ j := pow_pos (Nat.succ_pos j) j
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [← mul_pow]
  have hstep : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := by
    have h := Nat.choose_succ_right_eq n j
    linarith
  rw [hstep, mul_pow, pow_succ]
  have hkey : (n - j) ^ j ≤ n.choose j * (j + 1) ^ j := by
    calc (n - j) ^ j
        ≤ n.descFactorial j := sub_pow_le_descFactorial n j
      _ = j.factorial * n.choose j := Nat.descFactorial_eq_factorial_mul_choose n j
      _ = n.choose j * j.factorial := mul_comm _ _
      _ ≤ n.choose j * (j + 1) ^ j := Nat.mul_le_mul_left _ (factorial_le_succ_pow j)
  calc (n.choose j) ^ j * (n - j) ^ j
      ≤ (n.choose j) ^ j * (n.choose j * (j + 1) ^ j) := Nat.mul_le_mul_left _ hkey
    _ = (n.choose j) ^ j * n.choose j * (j + 1) ^ j := by ring

/-- Exact binomial geometric-mean monotonicity (`C(n, i)^{1/i} ≥ C(n, s)^{1/s}`) in exact `ℕ` form:
for `1 ≤ i ≤ s ≤ n`, `C(n, s)^i ≤ C(n, i)^s` (Section 8, Theorem 3(b) foundation). -/
theorem choose_pow_ge_choose_pow {n i s : ℕ} (hi : 1 ≤ i) (his : i ≤ s) (hsn : s ≤ n) :
    (n.choose s) ^ i ≤ (n.choose i) ^ s := by
  induction s, his using Nat.le_induction with
  | base => exact le_rfl
  | succ m him ih =>
    have hmn : m ≤ n := by omega
    have hih := ih hmn
    have hstep := choose_pow_succ_ge n m
    -- Raise hstep to power i and hih to power (m + 1), then cancel exponent m > 0:
    have hpow1 : ((n.choose (m + 1)) ^ i) ^ m ≤ ((n.choose i) ^ (m + 1)) ^ m := by
      calc ((n.choose (m + 1)) ^ i) ^ m
          = ((n.choose (m + 1)) ^ m) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((n.choose m) ^ (m + 1)) ^ i := Nat.pow_le_pow_left hstep i
        _ = ((n.choose m) ^ i) ^ (m + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((n.choose i) ^ m) ^ (m + 1) := Nat.pow_le_pow_left hih (m + 1)
        _ = ((n.choose i) ^ (m + 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    by_contra hlt
    have hlt' : (n.choose i) ^ (m + 1) < (n.choose (m + 1)) ^ i := not_le.mp hlt
    have hlt_pow : ((n.choose i) ^ (m + 1)) ^ m < ((n.choose (m + 1)) ^ i) ^ m :=
      Nat.pow_lt_pow_left hlt' (by omega)
    omega

/-- Ultra-dense log-mean `ln μ_s = ln C(n, s) - b * s * (s - 1) / 2` (Section 8, Theorem 3). -/
noncomputable def lnMu (n : ℕ) (b : ℝ) (s : ℕ) : ℝ :=
  Real.log (n.choose s : ℝ) - b * ((s : ℝ) * ((s : ℝ) - 1) / 2)

/-- Exact **Inequality (U1)** (Theorem 3(b), eq. (8.1)):
for every `1 ≤ i ≤ s ≤ n` and any real `b`,
`ln μ_i ≥ (i / s) * ln μ_s + b * i * (s - i) / 2`. -/
theorem ultradense_ineq_U1 {n i s : ℕ} (b : ℝ) (hi : 1 ≤ i) (his : i ≤ s) (hsn : s ≤ n) :
    ((i : ℝ) / (s : ℝ)) * lnMu n b s + b * (i : ℝ) * ((s : ℝ) - (i : ℝ)) / 2 ≤ lnMu n b i := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) his)
  have hci_pos : (0 : ℝ) < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_trans his hsn))
  have hcs_pos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hnat : ((n.choose s : ℝ)) ^ i ≤ ((n.choose i : ℝ)) ^ s := by
    exact_mod_cast choose_pow_ge_choose_pow hi his hsn
  have hlog := Real.log_le_log (pow_pos hcs_pos i) hnat
  rw [Real.log_pow, Real.log_pow] at hlog
  have hdiv : ((i : ℝ) / (s : ℝ)) * Real.log (n.choose s : ℝ) ≤ Real.log (n.choose i : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
    linarith
  unfold lnMu
  have halg : ((i : ℝ) / (s : ℝ)) * (Real.log (n.choose s : ℝ) - b * ((s : ℝ) * ((s : ℝ) - 1) / 2)) +
      b * (i : ℝ) * ((s : ℝ) - (i : ℝ)) / 2 =
      ((i : ℝ) / (s : ℝ)) * Real.log (n.choose s : ℝ) - b * ((i : ℝ) * ((i : ℝ) - 1) / 2) := by
    field_simp [ne_of_gt hs_pos]
    ring
  linarith

/-- Forward difference `Δ_j = ln μ_{j+1} - ln μ_j` (Section 8, Theorem 3(b) proof). -/
noncomputable def deltaMu (n : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  lnMu n b (j + 1) - lnMu n b j

/-- Exact monotonicity step `Δ_j ≥ Δ_{j+1} + b` for `j + 2 ≤ n` (Theorem 3(b) proof). -/
theorem ultradense_delta_step {n j : ℕ} (b : ℝ) (hjn : j + 2 ≤ n) :
    deltaMu n b (j + 1) + b ≤ deltaMu n b j := by
  have hcj0 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcj1 : (0 : ℝ) < (n.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcj2 : (0 : ℝ) < (n.choose (j + 2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hstep1 : (n.choose (j + 1) : ℝ) / (n.choose j : ℝ) = ((n - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have hnat : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast (by linarith [Nat.choose_succ_right_eq n j] :
        n.choose (j + 1) * (j + 1) = n.choose j * (n - j))
    have hj1p : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hcj0, hj1p]
    linarith
  have hstep2 : (n.choose (j + 2) : ℝ) / (n.choose (j + 1) : ℝ) =
      ((n - (j + 1) : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) := by
    have hnat : (n.choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) =
        (n.choose (j + 1) : ℝ) * ((n - (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by linarith [Nat.choose_succ_right_eq n (j + 1)] :
        n.choose (j + 2) * (j + 2) = n.choose (j + 1) * (n - (j + 1)))
    have hj2p : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hcj1, hj2p]
    linarith
  have hratio_le : ((n - (j + 1) : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) ≤
      ((n - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsub1 : ((n - (j + 1) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub0 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub1, hsub0]
    push_cast
    nlinarith
  have hlog_le : Real.log ((n.choose (j + 2) : ℝ) / (n.choose (j + 1) : ℝ)) ≤
      Real.log ((n.choose (j + 1) : ℝ) / (n.choose j : ℝ)) := by
    rw [hstep1, hstep2]
    refine Real.log_le_log ?_ hratio_le
    have hpos : (0 : ℝ) < ((n - (j + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [Real.log_div (ne_of_gt hcj2) (ne_of_gt hcj1),
    Real.log_div (ne_of_gt hcj1) (ne_of_gt hcj0)] at hlog_le
  unfold deltaMu lnMu
  push_cast
  linarith

/-- Iterated step bound: for `j ≤ u` and `u + 1 ≤ n`, `Δ_j ≥ Δ_u + (u - j) * b`. -/
theorem ultradense_delta_ge_add {n u j : ℕ} (b : ℝ) (hju : j ≤ u) (hun : u + 1 ≤ n) :
    deltaMu n b u + ((u - j : ℕ) : ℝ) * b ≤ deltaMu n b j := by
  induction u, hju using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have hm1 : m + 1 ≤ n := by omega
    have hih := ih hm1
    have hstep := ultradense_delta_step (n := n) (j := m) b (by omega)
    have hsub : ((m + 1 - j : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + 1 := by
      have : m + 1 - j = (m - j) + 1 := by omega
      rw [this]
      push_cast
      ring
    rw [hsub]
    linarith

/-- Exact **Upper-Bound Drop** (Theorem 3(b) proof):
for `2 ≤ u`, `u + 1 ≤ n`, `0 ≤ b`, and `ln μ_u ≤ √b`, we have
`ln μ_{u+1} ≤ 2 √b - (3/2) b` (in fact `≤ (1 + 1/u) √b - b(u + 1)/2`). -/
theorem ultradense_upper_drop {n u : ℕ} {b : ℝ}
    (hu2 : 2 ≤ u) (hun : u + 1 ≤ n) (hb : 0 ≤ b) (hmu : lnMu n b u ≤ Real.sqrt b) :
    lnMu n b (u + 1) ≤ 2 * Real.sqrt b - (3 / 2) * b := by
  have hln0 : lnMu n b 0 = 0 := by
    unfold lnMu
    simp
  have htele : ∑ j ∈ Finset.range u, deltaMu n b j = lnMu n b u := by
    unfold deltaMu
    rw [Finset.sum_range_sub (lnMu n b) u, hln0, sub_zero]
  have hsum_ge : ∑ j ∈ Finset.range u, (deltaMu n b u + ((u - j : ℕ) : ℝ) * b) ≤ lnMu n b u := by
    rw [← htele]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < u := Finset.mem_range.mp hj
    exact ultradense_delta_ge_add b (le_of_lt hjlt) hun
  have htri_nat_all : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (m - j) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift : ∀ j ∈ Finset.range m, m + 1 - (j + 1) = m - j := fun j _ => by omega
      rw [Finset.sum_congr rfl hshift]
      linarith
  have htri_nat : 2 * ∑ j ∈ Finset.range u, (u - j) = u * (u + 1) := htri_nat_all u
  have htri : ∑ j ∈ Finset.range u, ((u - j : ℕ) : ℝ) = (u : ℝ) * ((u : ℝ) + 1) / 2 := by
    have hr : (2 : ℝ) * ∑ j ∈ Finset.range u, ((u - j : ℕ) : ℝ) = (u : ℝ) * ((u : ℝ) + 1) := by
      exact_mod_cast htri_nat
    linarith
  have hsum_eval : ∑ j ∈ Finset.range u, (deltaMu n b u + ((u - j : ℕ) : ℝ) * b) =
      (u : ℝ) * deltaMu n b u + b * ((u : ℝ) * ((u : ℝ) + 1) / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, htri]
    ring
  rw [hsum_eval] at hsum_ge
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_ge2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hdelta_le : deltaMu n b u ≤ lnMu n b u / (u : ℝ) - b * ((u : ℝ) + 1) / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hu_pos]
    nlinarith
  have hnext : lnMu n b (u + 1) = lnMu n b u + deltaMu n b u := by
    unfold deltaMu; ring
  have hsqrt_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hdiv_le : lnMu n b u / (u : ℝ) ≤ Real.sqrt b := by
    rw [div_le_iff₀ hu_pos]
    nlinarith
  have hb_drop : (3 / 2 : ℝ) * b ≤ b * ((u : ℝ) + 1) / 2 := by
    nlinarith
  linarith

/-- Convexity of `x ↦ C(x, 2)` over nonnegative integer partitions:
`∑ a, C(f a, 2) ≤ C(∑ a, f a, 2)`. -/
theorem sum_choose_two_le_choose_two_sum {v : ℕ} (f : Fin v → ℕ) :
    ∑ a : Fin v, (f a).choose 2 ≤ (∑ a : Fin v, f a).choose 2 := by
  have h2 : 2 * ∑ a : Fin v, (f a).choose 2 ≤ 2 * (∑ a : Fin v, f a).choose 2 := by
    rw [Finset.mul_sum]
    have hL : ∑ a : Fin v, 2 * (f a).choose 2 = ∑ a : Fin v, f a * (f a - 1) :=
      Finset.sum_congr rfl fun a _ => two_mul_choose_two (f a)
    rw [hL, two_mul_choose_two]
    -- Compare via `∑ f a * f a ≤ (∑ f a)^2`:
    have hsq : ∑ a : Fin v, f a * f a ≤ (∑ a : Fin v, f a) * (∑ a : Fin v, f a) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      exact Nat.mul_le_mul_left (f a) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    have hsub1 : ∀ a : Fin v, f a * (f a - 1) + f a = f a * f a := fun a => by
      cases hfa : f a with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    have hsum1 : (∑ a : Fin v, f a * (f a - 1)) + ∑ a : Fin v, f a = ∑ a : Fin v, f a * f a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hsub1 a
    have hsum2 : (∑ a : Fin v, f a) * ((∑ a : Fin v, f a) - 1) + (∑ a : Fin v, f a) =
        (∑ a : Fin v, f a) * (∑ a : Fin v, f a) := by
      cases hS : ∑ a : Fin v, f a with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  omega

/-- Extremizer bound when `∑ f a = k` and every part satisfies `f a ≤ k - 1`:
`∑ a, C(f a, 2) ≤ C(k - 1, 2)` (attained by `(k - 1, 1, 0, ...)`). -/
theorem sum_choose_two_le_of_lt {v k : ℕ} (hk : 2 ≤ k) (f : Fin v → ℕ)
    (hsum : ∑ a : Fin v, f a = k) (hbound : ∀ a : Fin v, f a ≤ k - 1) :
    ∑ a : Fin v, (f a).choose 2 ≤ (k - 1).choose 2 := by
  by_cases hex : ∃ a0 : Fin v, f a0 = k - 1
  · obtain ⟨a0, ha0⟩ := hex
    have hrest : ∑ a ∈ Finset.univ.erase a0, f a = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a0)
      omega
    have hzero : ∀ a ∈ Finset.univ.erase a0, (f a).choose 2 = 0 := by
      intro a ha
      have hle1 : f a ≤ 1 := by
        have hsingle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) ha
        omega
      have : f a < 2 := by omega
      exact Nat.choose_eq_zero_of_lt this
    rw [← Finset.add_sum_erase Finset.univ (fun a => (f a).choose 2) (Finset.mem_univ a0),
      Finset.sum_eq_zero hzero, add_zero, ha0]
  · push Not at hex
    have hle2 : ∀ a : Fin v, f a ≤ k - 2 := fun a => by
      have h1 := hbound a
      have h2 := hex a
      omega
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hfz : ∀ a : Fin v, (f a).choose 2 = 0 := fun a => by
        have : f a = 0 := by have := hle2 a; omega
        simp [this]
      simp [hfz]
    · have h2 : 2 * ∑ a : Fin v, (f a).choose 2 ≤ 2 * (k - 1).choose 2 := by
        rw [Finset.mul_sum]
        have hL : ∑ a : Fin v, 2 * (f a).choose 2 = ∑ a : Fin v, f a * (f a - 1) :=
          Finset.sum_congr rfl fun a _ => two_mul_choose_two (f a)
        rw [hL, two_mul_choose_two]
        have hterm : ∀ a : Fin v, f a * (f a - 1) ≤ f a * (k - 3) := fun a => by
          have := hle2 a
          exact Nat.mul_le_mul_left (f a) (by omega)
        calc ∑ a : Fin v, f a * (f a - 1)
            ≤ ∑ a : Fin v, f a * (k - 3) := Finset.sum_le_sum fun a _ => hterm a
          _ = (∑ a : Fin v, f a) * (k - 3) := (Finset.sum_mul _ _ _).symm
          _ = k * (k - 3) := by rw [hsum]
          _ ≤ (k - 1) * (k - 1 - 1) := by
              cases k with
              | zero => omega
              | succ m =>
                cases m with
                | zero => omega
                | succ m' =>
                  cases m' with
                  | zero => omega
                  | succ m'' =>
                    have h1 : m'' + 1 + 1 + 1 - 3 = m'' := by omega
                    have h2 : m'' + 1 + 1 + 1 - 1 = m'' + 2 := by omega
                    have h3 : m'' + 2 - 1 = m'' + 1 := by omega
                    rw [h1, h2, h3]
                    nlinarith
      omega

/-- Exact **Theorem U(c) Negative `b`-Exponent Bound** (Section 8, Theorem 3(c) proof):
for `k ≥ 4`, `2 ≤ w ≤ k`, and any overlap partition `∑_{a=1}^v i_a = w` with `0 ≤ i_a ≤ k - 1`:
- if `2 ≤ w ≤ k - 1`, then `-w(k - 1)/2 + ∑ C(i_a, 2) ≤ -w(k - w)/2`;
- if `w = k`, then `-w(k - 1)/2 + ∑ C(i_a, 2) ≤ -(k - 1)`. -/
theorem ultradense_poisson_b_exponent {v k w : ℕ} (hk : 4 ≤ k)
    (f : Fin v → ℕ) (hsum : ∑ a : Fin v, f a = w) (hbound : ∀ a : Fin v, f a ≤ k - 1) :
    (w ≤ k - 1 →
      -((w : ℝ) * ((k : ℝ) - 1) / 2) + ∑ a : Fin v, ((f a).choose 2 : ℝ) ≤
        -((w : ℝ) * ((k : ℝ) - (w : ℝ)) / 2)) ∧
    (w = k →
      -((w : ℝ) * ((k : ℝ) - 1) / 2) + ∑ a : Fin v, ((f a).choose 2 : ℝ) ≤
        -((k : ℝ) - 1)) := by
  constructor
  · intro hw
    have hnat : ∑ a : Fin v, (f a).choose 2 ≤ w.choose 2 := by
      rw [← hsum]
      exact sum_choose_two_le_choose_two_sum f
    have hreal : ∑ a : Fin v, ((f a).choose 2 : ℝ) ≤ ((w.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [cast_choose_two_real] at hreal
    linarith
  · intro hwk
    rw [hwk] at hsum ⊢
    have hnat := sum_choose_two_le_of_lt (by omega : 2 ≤ k) f hsum hbound
    have hreal : ∑ a : Fin v, ((f a).choose 2 : ℝ) ≤ (((k - 1).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [cast_choose_two_real, Nat.cast_sub (by omega : 1 ≤ k)] at hreal
    push_cast at hreal
    linarith

/-! ## Section 4: Kernel-Verified Finite Regular-Graph Sanity Checks (Pure `decide`) -/

section FiniteSanityChecks

/-- The 5-cycle `C_5` as a decidable `SimpleGraph (Fin 5)`. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel cycle5.Adj := fun u v => by
  unfold cycle5
  dsimp only
  infer_instance

/-- Complete bipartite graph `K_{3,3}` as a 3-regular graph on `Fin 6`. -/
def k33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel k33.Adj := fun u v => by
  unfold k33
  dsimp only
  infer_instance

/-- `K_6 - M` (4-regular on `Fin 6`, `d̄ = 1`), whose complement is the 1-regular
perfect matching `{(0,1), (2,3), (4,5)}`. -/
def k6MinusMatching : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ¬ (u.val / 2 = v.val / 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun heq => h.2 heq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel k6MinusMatching.Adj := fun u v => by
  unfold k6MinusMatching
  dsimp only
  infer_instance

/-- Kernel check (`decide`): `C_5` is 2-regular, `C_5ᶜ` is 2-regular, and `α(C_5) = ω(C_5ᶜ) = 2`. -/
theorem cycle5_sanity :
    cycle5.IsRegularOfDegree 2 ∧
    cycle5ᶜ.IsRegularOfDegree 2 ∧
    alpha cycle5 = 2 ∧
    omega cycle5ᶜ = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · decide
  · decide

/-- Kernel check (`decide`): `K_{3,3}` is 3-regular, `K_{3,3}ᶜ = K_3 ⊔ K_3` is 2-regular,
and `α(K_{3,3}) = ω(K_{3,3}ᶜ) = 3`. -/
theorem k33_sanity :
    k33.IsRegularOfDegree 3 ∧
    k33ᶜ.IsRegularOfDegree 2 ∧
    alpha k33 = 3 ∧
    omega k33ᶜ = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro v; fin_cases v <;> decide
  · decide
  · decide

/-- Kernel check (`decide`): `K_6 - M` is 4-regular (`d̄ = 1`), its complement is 1-regular,
and `α(K_6 - M) = ω((K_6 - M)ᶜ) = 2`, illustrating Theorem 3(a) at `d̄ = 1`. -/
theorem k6MinusMatching_sanity :
    k6MinusMatching.IsRegularOfDegree 4 ∧
    k6MinusMatchingᶜ.IsRegularOfDegree 1 ∧
    alpha k6MinusMatching = 2 ∧
    omega k6MinusMatchingᶜ = 2 := by
  have hreg_c : k6MinusMatchingᶜ.IsRegularOfDegree 1 := by
    intro v; fin_cases v <;> decide
  have hreg : k6MinusMatching.IsRegularOfDegree 4 :=
    (isRegular_compl_iff k6MinusMatching (d := 4) (by decide)).mpr hreg_c
  obtain ⟨hω, hα⟩ := dbar_one_omega_and_alpha_eq_two k6MinusMatching (by decide) hreg_c
  exact ⟨hreg, hreg_c, hα, hω⟩

/-- Concrete relaxed induced-matching witness on `C_5` (`k = 2, r = 1`):
`T = {0}`, `P = {2, 3}` (matching edge `{2, 3}`), verified purely in the Lean kernel (`decide`).
Every outside vertex `w ∈ {1, 4}` has a neighbour in `P` (`1 ~ 2`, `4 ~ 3`), confirming Lemma 5.1. -/
def cycle5RelaxedWitness : InducedMatchingConfig cycle5 2 1 where
  T := {0}
  P := {2, 3}
  mate := fun x => if x = 2 then 3 else if x = 3 then 2 else x
  hr := by decide
  card_T := by decide
  card_P := by decide
  disj := by decide
  mate_mem := by decide
  mate_invol := by decide
  mate_adj := by decide
  induced_iff := by decide

theorem cycle5RelaxedWitness_isRelaxed : cycle5RelaxedWitness.IsRelaxed := by
  intro w
  fin_cases w <;> decide

end FiniteSanityChecks

end AlphaGnd
