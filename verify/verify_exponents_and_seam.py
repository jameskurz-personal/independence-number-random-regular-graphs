#!/usr/bin/env python3
"""
Deterministic zero-dependency verification of:
  1. Complete dense-regime exponent table across d = n^gamma from gamma = 3/7 + eps
     up to constant density, with the balanced coupling parameter delta = d^{-1/3}
     (equal to n^{-3/20} at d = n^{9/20}, giving symmetric n^{0.05} margins on both sides).
  2. Exact rational coupling-window derivation (gamma > 3/7) and present-edge
     constraint (gamma > 2/5).
  3. High-n evaluation of log R_0, log R_1, the regularity centre shift
     z_* - z_bin ~ -4 p L_d^2 / (q n a^3), and the Gumbel degree threshold width w_d.
  4. Independent verification of the intermediate-regime truncation repair:
     reproducing the unrestricted-r spurious hump near r/k in [0.41, 0.49] and
     confirming elimination under r <= r_C(k) = floor(k / L_n^3).
"""

from __future__ import annotations

import math
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from math import exp, log


def exponent_terms(gamma: float, ln_n: float, delta_exp: float) -> dict[str, float]:
    """Return log-magnitudes of every o(1) error term at d = n^gamma, delta = n^{-delta_exp}."""
    y = ln_n
    ld = gamma * y
    ll = log(ld)
    lk = y - ld + log(2.0 * ld)
    lp = ld - y
    has_R = gamma <= 0.55
    gap = y - 2.0 * ld
    lR = (math.log1p(exp(gap)) if gap < 500.0 else gap) + 6.0 * ll
    lI = lR + 3.0 * ll
    # q^k ~ (k / (e n))^2 ~ (2 L_d / (e d))^2; B_k = q^k + k p q^{k-1} ~ 2 L_d q^k
    lq_k = 2.0 * (log(2.0 * ld) - ld - 1.0)
    lB = lq_k + log(2.0 * ld)
    ldel = -delta_exp * y

    T: dict[str, float] = {}
    T["pk^4/n^2 (J term)"] = lp + 4.0 * lk - 2.0 * y
    T["pk^3/(nd) (eq 1 rem)"] = lp + 3.0 * lk - y - ld
    T["L_d^3/d (Sec 3.4)"] = 3.0 * ll - ld
    T["n B_k delta L_d"] = y + lB + ldel + ll
    T["n B_k / (d delta^2)"] = y + lB - (ld + 2.0 * ldel)
    T["lambda / delta"] = 2.0 * log(y) - ld - ldel
    T["(m/n) / delta"] = lk - y - ldel
    T["m B_k"] = lk + lB
    T["n B_k^2"] = y + 2.0 * lB
    T["Sec 6.3 b-bracket"] = 0.02 * ld + lk + y + lq_k + 2.0 * lp + (lR if has_R else 0.0)
    T["Sec 8.2 b-bracket"] = 0.03 * ld + lk + y + lq_k + 2.0 * lp + (lR if has_R else 0.0)
    T["Sec 8.2 n B_k^2 e^{2aj}"] = y + 2.0 * lB + 0.04 * ld
    if has_R:
        T["r' k / n"] = lR + lk - y
        T["(r')^2 / d"] = 2.0 * lR - ld
        T["n B_k R / k"] = y + lB + lR - lk
        T["n B_k p R"] = y + lB + lR + lp
        T["p I_0"] = lp + lI
        T["a I_0^2"] = lp + 2.0 * lI
        T["t I_0 k^2 / n"] = lp + lI + 2.0 * lk - y
        T["p R^2"] = lp + 2.0 * lR
        T["R^2 / k"] = 2.0 * lR - lk
        T["R^2 / (p n^2)"] = 2.0 * lR - lp - 2.0 * y
        T["D_k / R"] = (y + lB) - lR
        T["k^2 / (n I_0)"] = 2.0 * lk - y - lI
        T["I_0 / (k / L_d^2)"] = lI - lk + 2.0 * ll
        T["Sec 8.2 h-factor"] = 0.03 * ld + lp + lR
    else:
        T["D_k (R=0)"] = y + lB
        T["k^2 / n (I_0=0)"] = 2.0 * lk - y
    return T


def check_exponents() -> None:
    print("== 1. Balanced coupling window and dense-regime exponent audit (delta = d^{-1/3})")
    # Exact rational verification of the coupling inequalities:
    # Need 1 - 2*g < e < (3*g - 1)/2 and 2*(1 - 2*g) < g
    g_coupling_open = Fr(3, 7)
    g_present_open = Fr(2, 5)
    assert 1 - 2 * g_coupling_open == (3 * g_coupling_open - 1) / 2
    assert 2 * (1 - 2 * g_present_open) == g_present_open
    g_bench = Fr(9, 20)
    e_bal = g_bench / 3
    assert e_bal == Fr(3, 20)
    margin_lower = e_bal - (1 - 2 * g_bench)
    margin_upper = (g_bench - 2 * e_bal) - (1 - 2 * g_bench)
    assert margin_lower == Fr(1, 20) and margin_upper == Fr(1, 20)
    print(
        f"   Exact threshold: gamma > {g_coupling_open} (present-edge limit gamma > {g_present_open}); "
        f"at gamma={g_bench}, delta=d^(-1/3)=n^(-{e_bal}) gives symmetric margins "
        f"({margin_lower}, {margin_upper})"
    )

    # Check every exponent slope across gamma in [0.435, 0.999] with delta = d^{-1/3} (e = gamma/3)
    for gamma in (0.435, 0.45, 0.50, 0.55, 0.60, 0.999):
        e = gamma / 3.0
        t1 = exponent_terms(gamma, 1.0e6, e)
        t2 = exponent_terms(gamma, 2.0e6, e)
        worst_poly_slope = -999.0
        worst_name = ""
        for name in t1:
            slope = (t2[name] - t1[name]) / 1.0e6
            if name in ("D_k / R", "k^2 / (n I_0)"):
                # Purely logarithmic decay L_d^{-3} or L_d^{-7} when gamma <= 0.5
                assert slope <= 1e-9 and t1[name] < -20.0, f"Log ratio failed: {name} at g={gamma}"
            else:
                assert slope < -1e-4, f"Non-negative slope for {name} at g={gamma}: {slope}"
                if slope > worst_poly_slope:
                    worst_poly_slope = slope
                    worst_name = name
        # Verify exact symmetry of the two coupling exponents for gamma <= 0.55
        s_rel = (t2["n B_k delta L_d"] - t1["n B_k delta L_d"]) / 1.0e6
        s_add = (t2["n B_k / (d delta^2)"] - t1["n B_k / (d delta^2)"]) / 1.0e6
        assert abs(s_rel - s_add) < 1e-5, f"Coupling margins not balanced: {s_rel} vs {s_add}"
        print(
            f"   gamma={gamma:5.3f} (e={e:.4f}): all {len(t1):2d} terms vanish; "
            f"balanced coupling slope={s_rel:+.4f}, tightest poly={worst_poly_slope:+.4f} ({worst_name})"
        )


def dec_ln_gamma(z: Decimal) -> Decimal:
    """High-precision ln Gamma(z) via argument shift + Bernoulli Stirling series."""
    shift = Decimal(0)
    x = z
    while x < 25:
        shift += x.ln()
        x += 1
    # Bernoulli B_{2k} / (2k * (2k - 1)) for k = 1..8
    coeffs = [
        Decimal(1) / Decimal(12),
        Decimal(-1) / Decimal(360),
        Decimal(1) / Decimal(1260),
        Decimal(-1) / Decimal(1680),
        Decimal(1) / Decimal(1188),
        Decimal(-691) / Decimal(360360),
        Decimal(1) / Decimal(156),
        Decimal(-3617) / Decimal(122400),
    ]
    pi = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923")
    inv_x = Decimal(1) / x
    inv_x2 = inv_x * inv_x
    term = inv_x
    series = Decimal(0)
    for c in coeffs:
        series += c * term
        term *= inv_x2
    return (x - Decimal("0.5")) * x.ln() - x + Decimal("0.5") * (Decimal(2) * pi).ln() + series - shift


def solve_root_dec(fn, lo: Decimal, hi: Decimal) -> Decimal:
    flo = fn(lo)
    fhi = fn(hi)
    assert flo * fhi <= 0, f"Root not bracketed: f({lo})={flo}, f({hi})={fhi}"
    for _ in range(190):
        mid = (lo + hi) / Decimal(2)
        if fn(mid) * flo <= 0:
            hi = mid
        else:
            lo = mid
            flo = fn(lo)
    return (lo + hi) / Decimal(2)


def check_scales_and_regularity_shift() -> None:
    print("== 2. Scales of log R_0, log R_1, regularity shift z_* - z_bin, and w_d at n = 10^20")
    with localcontext() as ctx:
        ctx.prec = 60
        n = Decimal(10) ** 20
        cases = [
            ("n^0.45", Decimal(10) ** 9),
            ("n^0.50", Decimal(10) ** 10),
            ("n^0.60", Decimal(10) ** 12),
            ("n^0.75", Decimal(10) ** 15),
            ("n/2", n / Decimal(2)),
        ]
        for label, d in cases:
            p = d / (n - Decimal(1))
            q = Decimal(1) - p
            a = -q.ln()
            t = p / q
            Ld = d.ln()
            k_est = int((Decimal(2) * (Ld - Ld.ln() + Decimal(1) - Decimal(2).ln()) / a))
            K = Decimal(k_est) * Decimal(k_est - 1) / Decimal(2)
            h = Decimal(k_est - 1)
            log_R0 = Decimal(2) * t * K * K / (n * n)
            log_R1 = (
                -t * h * h / n
                + Decimal(2) * t * K * K / (n * n)
                - (t * h * h / (n * n))
                * (Decimal(2) + t / Decimal(2) + (Decimal(4) + t) * Decimal(k_est - 2))
            )

            def log_binom_dec(z: Decimal) -> Decimal:
                return dec_ln_gamma(n + Decimal(1)) - dec_ln_gamma(z + Decimal(1)) - dec_ln_gamma(n - z + Decimal(1))

            def Phi_reg(z: Decimal) -> Decimal:
                F0 = log_binom_dec(z) - a * z * (z - Decimal(1)) / Decimal(2)
                U = t * z * (z - Decimal(1)) * (z - Decimal(2)) / (Decimal(2) * n)
                qz = (-a * z).exp()
                Dz = Decimal("0.5") * n * z * p * (-a * (z - Decimal(1))).exp()
                return F0 - U - n * qz - Dz

            p0 = d / n
            q0 = Decimal(1) - p0
            a0 = -q0.ln()

            def Phi_bin(z: Decimal) -> Decimal:
                F0 = log_binom_dec(z) - a0 * z * (z - Decimal(1)) / Decimal(2)
                qz = (-a0 * z).exp()
                Dz = Decimal("0.5") * n * z * p0 * (-a0 * (z - Decimal(1))).exp()
                return F0 - n * qz - Dz

            z_approx = Decimal(2) * (Ld - Ld.ln() + Decimal(1) - Decimal(2).ln()) / a
            lo = max(Decimal(3), z_approx * Decimal("0.7"))
            hi = z_approx * Decimal("1.3") + Decimal(10)
            z_star = solve_root_dec(Phi_reg, lo, hi)
            z_bin = solve_root_dec(Phi_bin, lo, hi)
            shift = z_star - z_bin
            asymp_shift = -Decimal(4) * p * Ld * Ld / (q * n * (a ** 3))
            w_d = (n - Decimal(1)) * q / (z_star * (z_star - Decimal(1)) / Decimal(2))
            ratio = float(shift / asymp_shift)
            assert 0.5 < ratio < 1.5, f"Shift ratio out of asymptotic range at {label}: {ratio}"
            print(
                f"   d={label:6s}: log R0={float(log_R0):+.5e}, log R1={float(log_R1):+.5e}, "
                f"z*-z_bin={float(shift):+.6e} (asymp={float(asymp_shift):+.6e}), w_d={float(w_d):.4e}"
            )


def check_intermediate_truncation_repair() -> None:
    print("== 3. Intermediate-regime S1 truncation repair (eliminating r ~ 0.45k hump)")

    def ln_EX_scaled(Ld: float, x: float, kf: float) -> float:
        """Leading log E[X^{BH}_{k,r}] / (n/d) with r = x*k, kf = k*d/n."""
        t = (1.0 - x) * kf
        r = x * kf
        val = t * (Ld - log(t) + 1.0) - 0.5 * t * t
        if r > 0.0:
            val += r * (2.0 * Ld - log(2.0 * r) + 1.0) - 2.0 * r * t
        y = exp(-t) * (1.0 + t)
        return val + exp(Ld) * (math.log1p(-y) if y < 1.0 else -1e9)

    for Ld in (10, 15, 20, 30, 60, 120, 300):
        # True threshold from truncated small-r window r <= k / L^3
        def small_r_max(kf: float) -> float:
            # Scan x in [e^{-2 L_d}, L_d^{-3}]
            hi_x = 1.0 / (Ld**3)
            lo_x = max(1e-300, exp(-2.0 * Ld))
            steps = 200
            best = -1e18
            for j in range(steps + 1):
                x = lo_x * (hi_x / lo_x) ** (j / steps)
                val = ln_EX_scaled(Ld, x, kf)
                if val > best:
                    best = val
            return best

        lo, hi = 1.2 * Ld, 2.2 * Ld
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if small_r_max(mid) > 0.0:
                lo = mid
            else:
                hi = mid
        kf_true = lo
        # Confirm the unrestricted sum has a huge positive hump at r/k in (1/3, 1/2)
        hump_val, hump_x = max(
            (ln_EX_scaled(Ld, j / 1000.0, kf_true), j / 1000.0) for j in range(100, 900)
        )
        assert hump_val > 10.0 and 0.35 < hump_x < 0.50, f"Expected hump at L_d={Ld}"
        # Confirm truncated window r <= k / L_d^3 drops strictly below 0 right above kf_true
        above_trunc = small_r_max(kf_true * 1.01)
        assert above_trunc < 0.0, f"Truncated threshold failed at L_d={Ld}"
        print(
            f"   L_d={Ld:3d}: true k*d/n={kf_true:7.3f}; unrestricted hump = {hump_val:+10.2f} "
            f"at r/k={hump_x:.3f}; truncated r<=k/L^3 at 1.01*k* = {above_trunc:+.3f} (<0)"
        )


def main() -> None:
    check_exponents()
    check_scales_and_regularity_shift()
    check_intermediate_truncation_repair()
    print("ALL EXPONENT, SCALE, SHIFT, AND SEAM-REPAIR CHECKS PASSED.")


if __name__ == "__main__":
    main()
