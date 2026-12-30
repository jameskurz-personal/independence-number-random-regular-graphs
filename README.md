# Two-Point Concentration of the Independence Number of Random Regular Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

When every node in a large random network has the exact same number of neighbors, how big is the largest group of nodes with no direct links between them? Earlier methods could only pin down this maximum size across narrow degree ranges, because standard comparison tricks blur the answer and direct counting runs into clustering barriers around degree $\sqrt{n}$. This paper proves that two consecutive integers capture the answer with high probability across every growing degree up to the near-complete extreme, while pinning down the exact downward shift caused by uniform degrees and the limiting transition laws in dense and near-complete regimes.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 core formalization](lean/) · [Verification scripts](verify/) · [Companion chromatic-number repo](https://github.com/jameskurz-personal/chromatic-number-random-regular-graphs)

## Main theorems

Let $G_{n,d}$ be a uniformly random simple $d$-regular graph on $n$ vertices ($nd$ even). Standard binomial sandwiching couplings blur $\alpha(G_{n,d})$ across most degrees, while direct second-moment counts of independent sets hit a near-copy barrier around $d \asymp \sqrt{n}$.

- **Dense two-point concentration and Poisson critical window (Theorem 1).** For fixed $\varepsilon, \eta > 0$ and $n^{3/7 + \varepsilon} \le d \le (1 - \eta)n$ with $nd$ even, $\alpha(G_{n,d})$ lies on two explicit consecutive integers $\{u - 1, u\}$ with probability tending to $1$. In the critical window where $e^{\Phi(k)} \to \lambda \in (0, \infty)$, the trimmed count of induced-matching representatives converges to $\mathrm{Poisson}(\lambda)$, giving limiting probabilities $e^{-\lambda}$ and $1 - e^{-\lambda}$ on $k - 1$ and $k$.
- **Regularity centre shift and local Gumbel threshold (Theorem 2).** Throughout $n^{3/7 + \varepsilon} \le d \le (1 - \eta)n$, degree regularity shifts the real threshold centre below the matched binomial graph $G(n, d/n)$ by $-4p(\ln d)^2 / (q n a^3)$ to leading order, and stepping $d$ across a critical crossing traces the local Gumbel law $1 - \exp(-e^{-\xi})$ at width $w_d = (n - 1)(1 - d_c/(n - 1))/\binom{k}{2}$.
- **Ultra-dense complement regime (Theorem 3).** For $1 \le \bar{d} = n - 1 - d = o(n)$ with $n\bar{d}$ even, counting cliques in the complement proves two-point concentration across the full ultra-dense range: $\alpha \in \{2, 3\}$ with $\Pr(\alpha = 2) = \exp(-(\bar{d} - 1)^3/6) + o(1)$ for $\bar{d} \le n^{1/4}$, and $\alpha \in \{u - 1, u\}$ with Poisson critical windows ($k \ge 4$) for $\bar{d} \ge n^{1/4}$.
- **All growing degrees (Theorem 4).** Together with the sparse and intermediate estimates (including a two-line truncation repair $r \le \lfloor k/(\ln n)^3\rfloor$ removing a spurious large-matching hump in the intermediate overlap strip), this gives two-point concentration for every $d \to \infty$ with $d \le n - 2$ and $nd$ even. (The Poisson and Gumbel transition laws above are established in the dense and ultra-dense ranges, not extended to the whole growing-degree range.)

## Reproducing the checks

To run all three zero-dependency Python 3 standard-library suites, YAML metadata validation, Lean static hygiene audit, and temporary-directory LaTeX build (skipping the Lean compiler):

```sh
./verify_all.sh --python-only
```

To build and kernel-check the companion Lean 4.37.0 formalization (`AlphaGnd` and `Audit.lean`, requires [elan](https://github.com/leanprover/elan)):

```sh
./verify_all.sh --lean
```

Running `./verify_all.sh` with no flags runs the Python, YAML, Lean static hygiene, and LaTeX checks, and also builds `lean/` if `lake` is installed.

## Layout

- [`paper/`](paper/): Manuscript (`paper.tex` and `paper.pdf`) and CC BY 4.0 notice (`paper/LICENSE.md`).
- [`lean/`](lean/): Companion **Lean 4.37.0** + Mathlib library `AlphaGnd` (`5` `module`-headed files, `2,858` lines, `123` proved theorems, `85` audited theorems in `Audit.lean`, `0` warnings, `0` `sorry`/`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), with [`lean/README.md`](lean/README.md) and [`lean/formalization.yaml`](lean/formalization.yaml).
- [`verify/`](verify/): Three zero-dependency Python scripts checking finite rational exchange identities, edge-order averaging, 6-vertex induced-matching bounds, balanced coupling exponents, 60-digit evaluations at $n = 10^{20}$, seam truncation, and ultra-dense second-moment bounds.
- [`verify_all.sh`](verify_all.sh): One-command local runner matching [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## About

**Scope.** The companion Lean 4.37.0 library in [`lean/`](lean/) is a partial formalization that kernel-checks `85` audited theorems covering first-moment configuration-count ratios, second-order absence polynomial algebra, regularity centre displacement, balanced coupling exponents and seam coverage, the two-line truncation repair, finite-space Paley-Zygmund and two-point concentration, the deterministic induced-matching sandwich, Poisson and Gumbel crossing-threshold laws, complement-graph duality, and ultra-dense convexity bounds. The Python scripts in [`verify/`](verify/) test finite algebraic identities, exact rational inequalities, exponent margins, and high-precision evaluations of explicit formulas. The asymptotic switching and degree-sequence enumeration estimates and full proofs of Theorems 1 to 4 rest on the mathematical proofs in [`paper/paper.pdf`](paper/paper.pdf), with Theorem 4 assembling Theorems 1 and 3 together with the cited sparse and intermediate estimates.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof exploration, exposition, Lean 4 formalization, and verification scripts. Every theorem in `lean/` is checked by the Lean 4.37.0 kernel using only standard axioms; I have not checked every line of every written proof in the manuscript by hand, and the manuscript has not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**Related companion.** The companion repository [`chromatic-number-random-regular-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-regular-graphs) studies the chromatic number $\chi(G_{n,d})$ of dense random regular graphs via masked certificate interpolation and regular-space reserve switching, including a dense total-variation transfer $d_{\mathrm{TV}}(\alpha(G_{n,d}), \alpha(G(n, p))) = O((\ln n)^5/n)$ that complements the exact regularity shift and Poisson critical window proved here.

**License and citation.** Scripts, Lean formalization, and CI files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff).
