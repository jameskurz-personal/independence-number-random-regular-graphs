module

public import AlphaGnd.FirstMomentAndShift
public import AlphaGnd.TruncationAndSecondMoment
public import AlphaGnd.PoissonGumbelAndUltraDense

/-!
# Root Library: Companion Lean 4.37.0 Core Formalization for *Two-Point Concentration of the Independence Number of Random Regular Graphs*

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports the three zero-`sorry`, zero-`native_decide` Lean 4.37.0 modules:
1. `AlphaGnd.FirstMomentAndShift`: exact binomial and falling-factorial first-moment
   configuration-count ratio identities, forbidden-edge decomposition, threshold potential
   assembly `Φ(k) = F_0(k) - U(k) - n q^k - D_k`, exact `G_{n,d}` vs `G(n, d/n)` density
   and log-rate displacement, edge-order averaging identity for the second-order polynomial
   `J(F)`, exact two-clique union invariants (`ln R_0`, `ln R_1`), regularity centre
   displacement `-4 p L_d^2 / (q n a^3)`, quantitative MVT downward-shift theorem, local
   Gumbel degree-shift identity `U(k) w_d`, balanced coupling window `γ > 3/7` (`δ = d^{-1/3}`),
   and complete all-growing-degree seam coverage across all five regimes.
2. `AlphaGnd.TruncationAndSecondMoment`: two-line truncation repair (`r ≤ ⌊k / L_n^3⌋`),
   unrestricted vs strict forbidden-pair forward differences, hump-polynomial sign analysis,
   repaired threshold well-posedness, Range-3 overlap-ratio algebraic factorization and
   `(j / l)^l ≤ exp(j / e)`, finite probability spaces (`FinProb`) with Markov,
   Cauchy-Schwarz, Paley-Zygmund, and second-moment concentration lemmas, complete
   deterministic induced-matching sandwich (Lemma 5.1(i)-(ii)) for all finite simple graphs,
   and exact one-point / two-point concentration deductions.
3. `AlphaGnd.PoissonGumbelAndUltraDense`: Poisson `e^{-λ}` and Gumbel `exp(-exp(-t))`
   crossing-threshold algebra, global `e^{-1}`-Lipschitz bound, IVT root uniqueness,
   Poisson critical-window probability transfer, exact complement-graph duality
   (`α(G) = ω(Gᶜ)`, complement degree and parity, `d̄ = 1 ⟹ α = 2`), exact ultra-dense
   binomial power inequality `C(n, i)^s ≥ C(n, s)^i`, Inequality (U1), upper-bound drop
   `ln μ_{u+1} ≤ 2 √b - (3/2) b`, Theorem U(c) overlap-partition convexity bound, and
   pure-kernel (`decide`) finite regular-graph sanity checks (`C_5`, `K_{3,3}`, `K_6 - M`).

See `AlphaGnd/PoissonGumbelAndUltraDense.lean` for the explicit Honest Scope Declaration
distinguishing the Lean-4 verified algebraic, probabilistic, crossing-law, and graph-duality
core from paper-only asymptotic switching and enumeration estimates.
-/
