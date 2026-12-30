#!/usr/bin/env python3
"""
Deterministic zero-dependency verification of core algebraic, combinatorial,
and finite-graph identities for the independence number of random regular graphs.

Checks:
  1. Exact conditional exchange identity (Section 3.1) in exact rational
     arithmetic over all labelled d-regular graphs for (n, d) in
     {(7, 2), (7, 4), (8, 3), (8, 4)} with random forbidden and prescribed
     edges (including prescribed edges incident to the comparison vertex x).
  2. Exact edge-order averaging of the second-order polynomial J(F) over all
     edge permutations of 120 random graphs F (including graphs with triangles).
  3. Brute-force verification of the two-clique union invariants (E_i, W_i, Z_i, P_i)
     for all 33 pairs (k, i) with 2 <= k <= 7 and 0 <= i <= k.
  4. Exhaustive 6-vertex graph audit (all 2^15 = 32,768 labelled graphs):
     deterministic induced-matching sandwich and exact regular joint counts.
  5. Exact finite-n absence log-cumulants (wedge, disjoint pair, P_4, triangle,
     star K_{1,3}) and Neville 1/n extrapolation matching the polynomial J(F).
"""

from __future__ import annotations

import itertools
import math
import random
from collections import defaultdict
from fractions import Fraction as Fr
from math import comb, log


def enumerate_regular_graphs(n: int, d: int) -> list[tuple[int, ...]]:
    """Enumerate all labelled simple d-regular graphs on n vertices as bitmasks."""
    out: list[tuple[int, ...]] = []
    adj = [0] * n
    deg = [0] * n

    def rec(v: int) -> None:
        if v == n:
            out.append(tuple(adj))
            return
        need = d - deg[v]
        if need < 0:
            return
        cands = [w for w in range(v + 1, n) if deg[w] < d]
        if len(cands) < need:
            return
        for subset in itertools.combinations(cands, need):
            for w in subset:
                adj[v] |= 1 << w
                adj[w] |= 1 << v
                deg[w] += 1
            deg[v] += need
            rec(v + 1)
            deg[v] -= need
            for w in subset:
                adj[v] &= ~(1 << w)
                adj[w] &= ~(1 << v)
                deg[w] -= 1

    rec(0)
    return out


def popcount(x: int) -> int:
    return bin(x).count("1")


def has_edge(g: tuple[int, ...], e: tuple[int, int]) -> int:
    return (g[e[0]] >> e[1]) & 1


def check_exchange_identity() -> None:
    print("== 1. Exact conditional exchange identity over all d-regular graphs (n=7, 8)")
    rng = random.Random(5)
    tests = 0
    failures = 0
    for n, d in [(7, 2), (7, 4), (8, 3), (8, 4)]:
        graphs = enumerate_regular_graphs(n, d)
        print(f"   (n={n}, d={d}): {len(graphs)} labelled regular graphs")
        pairs = list(itertools.combinations(range(n), 2))
        x = n - 1
        v = 0
        u = 1
        cand = [e for e in pairs if e not in ((0, 1), (1, x))]
        for _ in range(60):
            F = [e for e in rng.sample(cand, rng.randint(1, 5)) if x not in e]
            P = [e for e in rng.sample(cand, rng.randint(0, 2)) if e not in F]
            conditioned = [
                g
                for g in graphs
                if not any(has_edge(g, e) for e in F)
                and all(has_edge(g, e) for e in P)
            ]
            if not conditioned:
                continue
            lhs = Fr(
                sum(has_edge(g, (u, v)) for g in conditioned)
                - sum(has_edge(g, (u, x)) for g in conditioned),
                len(conditioned),
            )
            Fv = [a + b for a, b in F if v in (a, b)]
            Pv = [a + b for a, b in P if v in (a, b)]
            Px = [a + b - x for a, b in P if x in (a, b)]
            rhs = Fr(0)
            for g in conditioned:
                common = popcount(g[v] & g[x])
                vx = has_edge(g, (v, x))
                B = 2 * (d - vx - common)
                if not (has_edge(g, (v, u)) ^ has_edge(g, (x, u))):
                    continue
                Tx = len(
                    {y for y in Fv if has_edge(g, (v, y)) ^ has_edge(g, (x, y))}
                    | {
                        y
                        for y in Px
                        if y != v and (has_edge(g, (v, y)) ^ has_edge(g, (x, y)))
                    }
                )
                Tv = len(
                    {
                        y
                        for y in Pv
                        if y != x and (has_edge(g, (v, y)) ^ has_edge(g, (x, y)))
                    }
                )
                rhs += Fr(Tx - Tv, B - Tx - Tv)
            rhs /= len(conditioned)
            tests += 1
            if lhs != rhs:
                failures += 1
    print(f"   Checked {tests} constraint sets, failures = {failures}")
    assert tests >= 200 and failures == 0, f"Exchange identity failed: {failures}/{tests}"


def check_J_order_averaging() -> None:
    print("== 2. Exact order-averaging of J(F) over all permutations of F (120 random graphs)")
    rng = random.Random(17)

    def J_direct(edges: list[tuple[int, int]], t: Fr) -> Fr:
        total = Fr(0)
        count = 0
        for order in itertools.permutations(edges):
            adj: dict[int, set[int]] = {}
            s = Fr(0)
            E = 0
            for u, v in order:
                nu = adj.get(u, set())
                nv = adj.get(v, set())
                fu = len(nu)
                fv = len(nv)
                Su = sum(len(adj[w]) for w in nu)
                Sv = sum(len(adj[w]) for w in nv)
                s += (1 + t / 2) * (fu * fu + fv * fv) + fu * fv + Su + Sv - 2 * E
                adj.setdefault(u, set()).add(v)
                adj.setdefault(v, set()).add(u)
                E += 1
            total += s
            count += 1
        return total / count

    def J_poly(edges: list[tuple[int, int]], t: Fr) -> Fr:
        deg: dict[int, int] = {}
        for u, v in edges:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        W = sum(comb(dv, 2) for dv in deg.values())
        Z = sum(comb(dv, 3) for dv in deg.values())
        P = sum((deg[u] - 1) * (deg[v] - 1) for u, v in edges)
        E = len(edges)
        return (2 + t / 2) * W + (2 + t) * Z + P - E * (E - 1)

    matches = 0
    with_triangle = 0
    for _ in range(120):
        m = rng.randint(4, 6)
        all_pairs = list(itertools.combinations(range(m), 2))
        F = rng.sample(all_pairs, min(len(all_pairs), rng.randint(3, 6)))
        t = Fr(rng.randint(1, 9), rng.randint(1, 9))
        if J_direct(F, t) == J_poly(F, t):
            matches += 1
        eset = set(F)
        if any(
            (x, y) in eset and (y, z) in eset and (x, z) in eset
            for x, y, z in itertools.combinations(range(m), 3)
        ):
            with_triangle += 1
    print(f"   J(F) exact matches: {matches}/120 (graphs with >= 1 triangle: {with_triangle})")
    assert matches == 120 and with_triangle >= 50


def check_two_clique_polynomials() -> None:
    print("== 3. Two-clique union invariants (E_i, W_i, Z_i, P_i) for 2 <= k <= 7")
    ok = 0
    total = 0
    for k in range(2, 8):
        for i in range(0, k + 1):
            A = set(range(k))
            B = set(range(i)) | set(range(k, 2 * k - i))
            F = {e for S in (A, B) for e in itertools.combinations(sorted(S), 2)}
            deg: dict[int, int] = {}
            for u, v in F:
                deg[u] = deg.get(u, 0) + 1
                deg[v] = deg.get(v, 0) + 1
            W = sum(comb(dv, 2) for dv in deg.values())
            Z = sum(comb(dv, 3) for dv in deg.values())
            P = sum((deg[u] - 1) * (deg[v] - 1) for u, v in F)
            b = k - i
            c = 2 * k - i - 1
            h = k - 1
            expected = (
                k * (k - 1) - comb(i, 2),
                i * comb(c, 2) + 2 * b * comb(h, 2),
                i * comb(c, 3) + 2 * b * comb(h, 3),
                comb(i, 2) * (c - 1) ** 2
                + 2 * i * b * (c - 1) * (h - 1)
                + 2 * comb(b, 2) * (h - 1) ** 2,
            )
            assert (len(F), W, Z, P) == expected, f"Mismatch at (k={k}, i={i})"
            ok += 1
            total += 1
    print(f"   Two-clique polynomial matches: {ok}/{total}")
    assert ok == 33


def check_exhaustive_six_vertex_sandwich() -> None:
    print("== 4. Exhaustive 6-vertex audit (32,768 graphs): induced-matching sandwich")
    n = 6
    all_pairs = list(itertools.combinations(range(n), 2))
    # Precompute all candidate subsets and matchings on n=6
    subsets_by_size = {s: list(itertools.combinations(range(n), s)) for s in range(1, n + 1)}

    def indep_number(adj: list[int]) -> int:
        for k in range(n, 0, -1):
            for S in subsets_by_size[k]:
                mask = 0
                for v in S:
                    mask |= 1 << v
                if all((adj[v] & mask) == 0 for v in S):
                    return k
        return 0

    def has_relaxed_config(adj: list[int], k: int) -> bool:
        for r in range(0, min(k, n - k) + 1):
            s = k + r
            for A in subsets_by_size[s]:
                amask = 0
                for v in A:
                    amask |= 1 << v
                # Check if G[A] is an induced matching of size r
                degs = [popcount(adj[v] & amask) for v in A]
                if degs.count(0) != k - r or degs.count(1) != 2 * r:
                    continue
                tmask = 0
                pmask = 0
                for v, dv in zip(A, degs):
                    if dv == 0:
                        tmask |= 1 << v
                    else:
                        pmask |= 1 << v
                # Check relaxed exterior condition
                outside_ok = True
                for w in range(n):
                    if amask & (1 << w):
                        continue
                    if (adj[w] & pmask) == 0 and popcount(adj[w] & tmask) < 2:
                        outside_ok = False
                        break
                if outside_ok:
                    return True
        return False

    checked = 0
    for bits in range(1 << 15):
        adj = [0] * n
        for idx, (u, v) in enumerate(all_pairs):
            if (bits >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        alpha = indep_number(adj)
        assert has_relaxed_config(adj, alpha), f"Sandwich lower existential failed at bits={bits}"
        if alpha < n:
            assert not has_relaxed_config(adj, alpha + 1), f"Sandwich upper failed at bits={bits}"
        checked += 1
    print(f"   Verified deterministic sandwich on all {checked} labelled 6-vertex graphs")
    assert checked == 32768


def check_exact_cumulants_and_extrapolation() -> None:
    print("== 5. Exact finite-n absence cumulants and 1/n extrapolation vs J(F)")
    memo: dict[tuple[int, ...], int] = {}

    def count_graphs(hist: list[int]) -> int:
        a = len(hist) - 1
        while a > 0 and hist[a] == 0:
            a -= 1
        if a == 0:
            return 1
        key = tuple(hist[1 : a + 1])
        if key in memo:
            return memo[key]
        h = list(hist[: a + 1])
        h[a] -= 1
        res = 0
        if sum(h[1:]) >= a:
            def rec(j: int, need: int, w: int, cur: list[int]) -> None:
                nonlocal res
                if j == 0:
                    if need == 0:
                        res += w * count_graphs(cur)
                    return
                hi = min(need, h[j])
                for c in range(hi + 1):
                    nxt = list(cur)
                    nxt[j] -= c
                    nxt[j - 1] += c
                    rec(j - 1, need - c, w * comb(h[j], c), nxt)

            rec(a, a, 1, list(h))
        memo[key] = res
        return res

    def count_with_internal_degrees(n: int, d: int, m: int, degs: tuple[int, ...]) -> int:
        states: dict[tuple[int, ...], int] = {tuple([0] * d + [n - m]): 1}
        for deg_v in degs:
            need_v = d - deg_v
            if need_v < 0:
                return 0
            nxt_states: dict[tuple[int, ...], int] = defaultdict(int)
            for h, w in states.items():
                def rec(j: int, need: int, ww: int, cur: list[int]) -> None:
                    if j == 0:
                        if need == 0:
                            nxt_states[tuple(cur)] += ww
                        return
                    hi = min(need, h[j])
                    for c in range(hi + 1):
                        nxt = list(cur)
                        nxt[j] -= c
                        nxt[j - 1] += c
                        rec(j - 1, need - c, ww * comb(h[j], c), nxt)

                rec(d, need_v, w, list(h))
            states = nxt_states
        return sum(w * count_graphs(list(h)) for h, w in states.items())

    def log_frac(x: Fr) -> float:
        fx = float(x)
        return math.log1p(float(x - 1)) if abs(fx - 1.0) < 0.5 else log(fx)

    def neville_to_zero(ns: list[int], ys: list[float]) -> float:
        xs = [1.0 / n for n in ns]
        vals = list(ys)
        for m in range(1, len(vals)):
            vals = [
                (xs[i + m] * vals[i] - xs[i] * vals[i + 1]) / (xs[i + m] - xs[i])
                for i in range(len(vals) - 1)
            ]
        return vals[0]

    pairs4 = list(itertools.combinations(range(4), 2))
    # Exact check at t = 1/2 (d/(n-1) = 1/3) for n = 10, 13, 16 (fast in pure Python)
    series: dict[str, list[float]] = {k: [] for k in ("wedge", "disjoint", "P4", "tri", "star")}
    ns_half = [10, 13, 16, 19]
    for n, d in [(10, 3), (13, 4), (16, 5), (19, 6)]:
        deg_cache: dict[tuple[int, ...], int] = {}
        counts_by_bits: dict[int, int] = {}
        for bits in range(64):
            dg = [0, 0, 0, 0]
            for idx, (u, v) in enumerate(pairs4):
                if (bits >> idx) & 1:
                    dg[u] += 1
                    dg[v] += 1
            key = tuple(sorted(dg))
            if key not in deg_cache:
                deg_cache[key] = count_with_internal_degrees(n, d, 4, key)
            counts_by_bits[bits] = deg_cache[key]
        total_g = sum(counts_by_bits.values())

        def P_absent(F: list[tuple[int, int]]) -> Fr:
            mask = sum(1 << pairs4.index(e) for e in F)
            return Fr(sum(v for b, v in counts_by_bits.items() if (b & mask) == 0), total_g)

        def D2(F: list[tuple[int, int]]) -> float:
            a, b = F
            return log_frac(P_absent(F) / (P_absent([a]) * P_absent([b])))

        def D3(F: list[tuple[int, int]]) -> float:
            a, b, c = F
            ratio = (
                P_absent(F)
                * P_absent([a])
                * P_absent([b])
                * P_absent([c])
                / (P_absent([a, b]) * P_absent([a, c]) * P_absent([b, c]))
            )
            return log_frac(ratio)

        # Verify exact single-edge & pair covariances on G_{n,d}
        p = Fr(d, n - 1)
        q = 1 - p
        # Two incident edges have covariance -pq/(n-2); disjoint have +2pq/((n-2)(n-3))
        cov_wedge = P_absent([(0, 1), (0, 2)]) - P_absent([(0, 1)]) * P_absent([(0, 2)])
        cov_disj = P_absent([(0, 1), (2, 3)]) - P_absent([(0, 1)]) * P_absent([(2, 3)])
        assert cov_wedge == -p * q / (n - 2), f"Incident covariance mismatch at n={n}"
        assert cov_disj == 2 * p * q / ((n - 2) * (n - 3)), f"Disjoint covariance mismatch at n={n}"

        w_val = n * D2([(0, 1), (0, 2)])
        dj_val = n * n * D2([(0, 1), (2, 3)])
        p4_val = n * n * D3([(0, 1), (1, 2), (2, 3)])
        tr_val = n * n * D3([(0, 1), (1, 2), (0, 2)])
        st_val = n * n * D3([(0, 1), (0, 2), (0, 3)])
        series["wedge"].append(w_val)
        series["disjoint"].append(dj_val)
        series["P4"].append(p4_val)
        series["tri"].append(tr_val)
        series["star"].append(st_val)
        print(
            f"   n={n:2d} d={d} (t=0.5): n*D2(wedge)={w_val:+.4f}, "
            f"n^2*D2(disj)={dj_val:+.4f}, n^2*D3(P4)={p4_val:+.4f}, "
            f"tri={tr_val:+.4f}, star={st_val:+.4f}"
        )

    targets = {"wedge": -0.5, "disjoint": 1.0, "P4": -0.5, "tri": -1.5, "star": -1.25}
    for name, target in targets.items():
        ext = neville_to_zero(ns_half, series[name])
        rel = abs(ext - target) / abs(target)
        print(f"   Extrapolated (t=0.5, 4-pt) {name:8s}: {ext:+.4f} vs theory {target:+.4f} (rel err {rel:.2%})")
        assert rel < 0.08, f"Extrapolation mismatch for {name}: {ext} vs {target}"


def main() -> None:
    check_exchange_identity()
    check_J_order_averaging()
    check_two_clique_polynomials()
    check_exhaustive_six_vertex_sandwich()
    check_exact_cumulants_and_extrapolation()
    print("ALL IDENTITY, POLYNOMIAL, SANDWICH, AND CUMULANT CHECKS PASSED.")


if __name__ == "__main__":
    main()
