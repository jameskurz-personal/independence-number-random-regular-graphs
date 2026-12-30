# `AlphaGnd`: Companion Lean 4.37.0 Core Formalization

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.

This directory holds a standalone **Lean 4.37.0** + Mathlib library (`AlphaGnd`) formally checking the deterministic, algebraic, finite-probability, crossing-law, truncation-repair, and complement-duality core supporting *Two-Point Concentration of the Independence Number of Random Regular Graphs* ([`../paper/paper.pdf`](../paper/paper.pdf)).

## Verification Summary

- **Toolchain:** `leanprover/lean4:v4.37.0` (pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).
- **Inventory:** `5` Lean files (`2,858` lines total), every file starting with a `module` header; `123` proved theorems/lemmas (`45` definitions/structures); `85` audited theorems checked by `#check` and `#print axioms` in [`Audit.lean`](Audit.lean).
- **Hygiene and axioms:** `0` warnings, `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`. Every audited theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Reproducing the Lean Build

From this directory (requires [elan](https://github.com/leanprover/elan) and Git):

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Or from the repository root:

```sh
./verify_all.sh --lean
```

## Module Map

- [`AlphaGnd.lean`](AlphaGnd.lean) (`39` lines): root library entry point importing all three modules.
- [`AlphaGnd/FirstMomentAndShift.lean`](AlphaGnd/FirstMomentAndShift.lean) (`597` lines, `35` proved theorems, `28` audited): exact binomial and falling-factorial configuration-count ratio identities, forbidden-edge decomposition, threshold potential assembly $\Phi(k) = F_0(k) - U(k) - n q^k - D_k$, exact $G_{n,d}$ vs. $G(n, d/n)$ density and log-rate displacement, edge-order averaging identity for the second-order absence polynomial $J(F)$, exact two-clique union invariants and $\ln R_0$, $\ln R_1$ polynomials, regularity centre displacement $-4p L_d^2/(q n a^3)$, quantitative MVT downward-shift theorem, local Gumbel degree-shift identity $U(k) w_d$, balanced coupling window $\gamma > 3/7$ ($\delta = d^{-1/3}$), and complete all-growing-degree seam coverage across all five regimes.
- [`AlphaGnd/TruncationAndSecondMoment.lean`](AlphaGnd/TruncationAndSecondMoment.lean) (`1,085` lines, `49` proved theorems, `25` audited): two-line truncation repair ($r \le \lfloor k / L_n^3\rfloor$), unrestricted vs. strict forbidden-pair forward differences, hump-polynomial sign analysis, repaired threshold well-posedness, Range-3 overlap-ratio algebraic factorization and $(j/l)^l \le \exp(j/e)$, finite probability spaces (`FinProb`) with Markov, Cauchy-Schwarz, Paley-Zygmund, and second-moment zero-probability bounds, complete deterministic induced-matching sandwich (Lemma 5.1(i)-(ii)) for all finite simple graphs, and exact one-point and two-point concentration deductions.
- [`AlphaGnd/PoissonGumbelAndUltraDense.lean`](AlphaGnd/PoissonGumbelAndUltraDense.lean) (`947` lines, `39` proved theorems, `32` audited): Poisson $e^{-\lambda}$ and Gumbel $\exp(-e^{-t})$ crossing-threshold algebra, global $e^{-1}$-Lipschitz bound, IVT root uniqueness, critical-window probability transfer, exact complement-graph duality ($\alpha(G) = \omega(G^c)$, complement degree and parity, $\bar{d} = 1 \implies \alpha = 2$), exact ultra-dense binomial power inequality $\binom{n}{i}^s \ge \binom{n}{s}^i$, Inequality (U1), upper-bound drop $\ln \mu_{u+1} \le 2\sqrt{b} - \frac{3}{2}b$, Theorem U(c) overlap-partition convexity bound, and pure-kernel (`decide`) finite regular-graph checks ($C_5$, $K_{3,3}$, $K_6 - M$, and an explicit relaxed witness on $C_5$).
- [`Audit.lean`](Audit.lean) (`190` lines): `#check` and `#print axioms` verification for all `85` audited theorems.
- [`formalization.yaml`](formalization.yaml): structured metadata and honest partial-formalization scope declaration.

## Explicit Scope Boundary

This Lean 4.37.0 package is a **partial formalization** covering the deterministic, algebraic, finite-probability, crossing-law, truncation-repair, and complement-duality core listed above. It **does not** formalize the paper-only asymptotic random-graph concentration estimates in the manuscript: dense degree-sequence enumeration input (Liebenau-Wormald, Section 2), asymptotic switching estimates, codegree concentration, and $O(\cdot)$/$o(\cdot)$ error bounds for the conditional exchange identity (Section 3) and present-edge probabilities (Lemmas 3.4 and 8.1), column-sum truncation and two-sided Bernoulli rejection-sampling coupling for exterior coverage (Section 4), asymptotic Poisson factorial-moment convergence $\mathbb{E}[(Z_k)_v] \to \lambda^v$ (Sections 6.2 and 8), or the companion sparse, lower-polynomial, and intermediate switching/configuration-model arguments cited in Theorem 4. Those asymptotic arguments rest on the mathematical proofs in [`../paper/paper.pdf`](../paper/paper.pdf).
