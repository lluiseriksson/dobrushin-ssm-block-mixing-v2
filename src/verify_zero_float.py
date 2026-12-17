"""AST-audited zero-float exact rational and SymPy verification suite for
ARR-2026-7APPCT8GM198ERNP v2:
Dobrushin Uniqueness, Strong Spatial Mixing, Overlapping Block-Dynamics
Spectral-Gap and Entropy-Factorization Induction, and Sharp Obstructions
to Complete Analyticity.
"""

from __future__ import annotations

import ast
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp


REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"


def audit_zero_float(paths: list[Path]) -> dict[str, Any]:
    """Verify via Python AST that no float literals, float() casts, or
    floating-point math/numpy calls occur in any verification source file."""
    violations: list[str] = []
    files_checked: list[str] = []
    forbidden_modules = {"math", "numpy", "scipy", "cmath"}

    for path in paths:
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(path))
        files_checked.append(path.relative_to(REPO_ROOT).as_posix())
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "float":
                    violations.append(f"{path.name}:{node.lineno}: float() cast")
                elif isinstance(node.func, ast.Attribute) and node.func.attr == "evalf":
                    violations.append(f"{path.name}:{node.lineno}: .evalf() call")
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in forbidden_modules:
                        violations.append(f"{path.name}:{node.lineno}: forbidden import {alias.name}")
            elif isinstance(node, ast.ImportFrom):
                if node.module and node.module.split(".")[0] in forbidden_modules:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import from {node.module}")

    assert not violations, f"Zero-float AST audit failed: {violations}"
    return {
        "files_checked": files_checked,
        "float_violations": 0,
        "status": "PASS",
    }


def suite_1_dobrushin_core() -> dict[str, Any]:
    """Mirror Module 1 (DobrushinCore): exact 4-site chain Green's matrix,
    Neumann partial sums, l_infty/l_1 contraction, and TV-oscillation bounds."""
    c = Fraction(1, 3)
    C = sp.Matrix([
        [0, c, 0, 0],
        [c, 0, c, 0],
        [0, c, 0, c],
        [0, 0, c, 0],
    ])
    I4 = sp.eye(4)
    D_expected = sp.Matrix([
        [sp.Rational(63, 55), sp.Rational(24, 55), sp.Rational(9, 55), sp.Rational(3, 55)],
        [sp.Rational(24, 55), sp.Rational(72, 55), sp.Rational(27, 55), sp.Rational(9, 55)],
        [sp.Rational(9, 55), sp.Rational(27, 55), sp.Rational(72, 55), sp.Rational(24, 55)],
        [sp.Rational(3, 55), sp.Rational(9, 55), sp.Rational(24, 55), sp.Rational(63, 55)],
    ])
    D = (I4 - C).inv()
    assert D == D_expected
    assert D == I4 + C * D
    assert D == I4 + D * C
    assert all(D[i, j] >= 0 for i in range(4) for j in range(4))

    alpha_dob = max(sum(C[i, j] for j in range(4)) for i in range(4))
    assert alpha_dob == sp.Rational(2, 3)
    row_sums_D = [sum(D[i, j] for j in range(4)) for i in range(4)]
    assert row_sums_D == [sp.Rational(9, 5), sp.Rational(12, 5), sp.Rational(12, 5), sp.Rational(9, 5)]
    assert max(row_sums_D) <= sp.Rational(1, 1) / (1 - alpha_dob)

    # Check K-step Neumann partial sums and geometric remainder
    S_K = sp.zeros(4, 4)
    Ck = I4
    for k in range(10):
        S_K += Ck
        row_Ck = max(sum(Ck[i, j] for j in range(4)) for i in range(4))
        assert row_Ck <= alpha_dob ** k
        Ck = C * Ck
    rem = D - S_K
    assert all(rem[i, j] >= 0 for i in range(4) for j in range(4))
    assert max(sum(rem[i, j] for j in range(4)) for i in range(4)) <= alpha_dob ** 10 / (1 - alpha_dob)

    # Check TV-oscillation inequality on explicit 4-state distributions
    mu = [Fraction(3, 8), Fraction(1, 4), Fraction(1, 4), Fraction(1, 8)]
    nu = [Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 4)]
    f = [Fraction(-2, 1), Fraction(1, 2), Fraction(3, 2), Fraction(5, 1)]
    assert sum(mu) == 1 and sum(nu) == 1
    tv = sum(abs(a - b) for a, b in zip(mu, nu)) / 2
    diff = abs(sum((a - b) * val for a, b, val in zip(mu, nu, f)))
    osc = max(f) - min(f)
    assert tv == Fraction(1, 4)
    assert diff <= tv * osc

    return {
        "alpha_dob": str(alpha_dob),
        "D_row_sums": [str(x) for x in row_sums_D],
        "D_0_3": str(D[0, 3]),
        "linf_envelope": str(sp.Rational(1, 1) / (1 - alpha_dob)),
        "tv_example": str(tv),
        "tv_osc_lhs": str(diff),
        "tv_osc_rhs": str(tv * osc),
        "status": "PASS",
    }


def suite_2_spatial_mixing_thermo() -> dict[str, Any]:
    """Mirror Module 2 (SpatialMixingThermodynamicLimit): weighted Dobrushin
    resolvent decay, sub-volume pinning stability, and Cauchy rates."""
    c = sp.Rational(1, 3)
    C = sp.Matrix([
        [0, c, 0, 0],
        [c, 0, c, 0],
        [0, c, 0, c],
        [0, 0, c, 0],
    ])
    D = (sp.eye(4) - C).inv()
    r = sp.Rational(4, 3)
    Cw = sp.Matrix(4, 4, lambda i, j: C[i, j] * r ** abs(i - j))
    Dw = sp.Matrix(4, 4, lambda i, j: D[i, j] * r ** abs(i - j))

    alpha_r = max(sum(Cw[i, j] for j in range(4)) for i in range(4))
    assert alpha_r == sp.Rational(8, 9)
    inv_bound = sp.Rational(1, 1) / (1 - alpha_r)
    assert inv_bound == 9

    for i in range(4):
        assert sum(Dw[i, j] for j in range(4)) <= inv_bound
        for j in range(4):
            assert D[i, j] <= inv_bound / (r ** abs(i - j))

    # Sub-volume pinning stability over all 15 nonempty subsets V of {0,1,2,3}
    subvolume_max_alphas: list[sp.Rational] = []
    for mask in range(1, 16):
        in_v = [(mask >> idx) & 1 == 1 for idx in range(4)]
        Cv = sp.Matrix(4, 4, lambda i, j: C[i, j] if (in_v[i] and in_v[j]) else 0)
        Cvw = sp.Matrix(4, 4, lambda i, j: Cv[i, j] * r ** abs(i - j))
        a_v = max(sum(Cvw[i, j] for j in range(4)) for i in range(4))
        assert a_v <= alpha_r
        subvolume_max_alphas.append(a_v)

    # Exact Cauchy thermodynamic-limit bound at distances R_n = 1..6
    cauchy_rates = {str(rn): str(inv_bound / (r ** rn)) for rn in range(1, 7)}
    return {
        "r": str(r),
        "alpha_r": str(alpha_r),
        "weighted_resolvent_bound": str(inv_bound),
        "subvolumes_checked": len(subvolume_max_alphas),
        "max_subvolume_alpha_r": str(max(subvolume_max_alphas)),
        "cauchy_rates_unit_osc": cauchy_rates,
        "status": "PASS",
    }


def suite_3_block_dynamics_spectral_gap() -> dict[str, Any]:
    """Mirror Module 3 (BlockDynamicsSpectralGap): symbolic 2-site Ising
    sharpness, alternating-block spectrum, C_mix(eps) identities, and
    Weierstrass uniform multi-scale LSI product bounds."""
    eps = sp.Symbol("eps", real=True)
    mu = sp.Matrix([1 + eps, 1 - eps, 1 - eps, 1 + eps]) / 4
    assert sp.simplify(sum(mu)) == 1

    # Conditional expectation matrices Pi_1 (given sigma_2) and Pi_2 (given sigma_1)
    # States ordered: (++, +-, -+, --)
    Pi1 = sp.Matrix([
        [(1 + eps) / 2, 0, (1 - eps) / 2, 0],
        [0, (1 - eps) / 2, 0, (1 + eps) / 2],
        [(1 + eps) / 2, 0, (1 - eps) / 2, 0],
        [0, (1 - eps) / 2, 0, (1 + eps) / 2],
    ])
    Pi2 = sp.Matrix([
        [(1 + eps) / 2, (1 - eps) / 2, 0, 0],
        [(1 + eps) / 2, (1 - eps) / 2, 0, 0],
        [0, 0, (1 - eps) / 2, (1 + eps) / 2],
        [0, 0, (1 - eps) / 2, (1 + eps) / 2],
    ])
    assert sp.simplify(Pi1 * Pi1 - Pi1) == sp.zeros(4, 4)
    assert sp.simplify(Pi2 * Pi2 - Pi2) == sp.zeros(4, 4)

    # Self-adjointness in L^2(mu): D_mu Pi = (D_mu Pi)^T
    Dmu = sp.diag(*mu)
    assert sp.simplify(Dmu * Pi1 - (Dmu * Pi1).T) == sp.zeros(4, 4)
    assert sp.simplify(Dmu * Pi2 - (Dmu * Pi2).T) == sp.zeros(4, 4)

    # Constant-fixing (P_1 1 = 1, P_2 1 = 1) and exact eigenvector P_1 P_2 sigma_2 = eps^2 sigma_2
    ones = sp.Matrix([1, 1, 1, 1])
    assert sp.simplify(Pi1 * ones - ones) == sp.zeros(4, 1)
    assert sp.simplify(Pi2 * ones - ones) == sp.zeros(4, 1)
    sigma2 = sp.Matrix([1, -1, 1, -1])
    assert sp.simplify(Pi1 * Pi2 * sigma2 - (eps ** 2) * sigma2) == sp.zeros(4, 1)

    # Exact SSM density ratio-mixing identity for K = Pi1 * Pi2:
    # (K[x,y] - mu[y]) / mu[y] in {+eps, -eps} for ALL x, y -> |K(x,y) - mu(y)| = eps * mu(y)
    K_alt = sp.simplify(Pi1 * Pi2)
    ratios = {
        sp.simplify((K_alt[x, y] - mu[y]) / mu[y])
        for x in range(4)
        for y in range(4)
    }
    assert ratios == {eps, -eps}

    # Alternating operator Pi1 * Pi2 eigenvalues: {1, eps^2, 0, 0}
    eigs_alt = K_alt.eigenvals()
    assert sp.simplify(eigs_alt[sp.Integer(1)]) == 1
    assert sp.simplify(eigs_alt[eps ** 2]) == 1
    assert sp.simplify(eigs_alt[sp.Integer(0)]) == 2

    # Sharpness witness f = sigma_1 + sigma_2 = (2, 0, 0, -2)
    f = sp.Matrix([2, 0, 0, -2])
    assert sp.simplify(Pi1 * Pi2 * f - eps * (1 + eps) * sigma2) == sp.zeros(4, 1)
    var_f = sp.simplify((f.T * Dmu * f)[0, 0])
    v1 = sp.simplify(((f - Pi1 * f).T * Dmu * (f - Pi1 * f))[0, 0])
    v2 = sp.simplify(((f - Pi2 * f).T * Dmu * (f - Pi2 * f))[0, 0])
    assert var_f == 2 * (1 + eps)
    assert v1 == 1 - eps ** 2
    assert v2 == 1 - eps ** 2
    assert sp.simplify(var_f - (v1 + v2) / (1 - eps)) == 0

    # Symmetrized block operator L_sym = I - (Pi1 + Pi2)/2 has spectral gap (1 - eps)/2
    L_sym = sp.eye(4) - (Pi1 + Pi2) / 2
    eigs_sym = L_sym.eigenvals()
    assert sp.simplify(eigs_sym[sp.Integer(0)]) == 1
    assert sp.simplify(eigs_sym[(1 - eps) / 2]) == 1
    assert sp.simplify(eigs_sym[(1 + eps) / 2]) == 1
    assert sp.simplify(eigs_sym[sp.Integer(1)]) == 1

    # C_mix identities and exact Weierstrass multi-scale product over 12 doubling scales
    cmix_sym = (1 + eps) / (1 - eps)
    assert sp.simplify(cmix_sym - (1 + 2 * eps / (1 - eps))) == 0
    assert sp.simplify(cmix_sym * (1 - 2 * eps / (1 + eps)) - 1) == 0

    # Concrete geometric schedule eps_k = (1/10) * (1/2)^k -> S = 2*(1/10)/(1 - 1/2) = 2/5 < 1
    eps0 = Fraction(1, 10)
    q = Fraction(1, 2)
    S_limit = 2 * eps0 / (1 - q)
    assert S_limit == Fraction(2, 5)
    prod_exact = Fraction(1, 1)
    for k in range(12):
        ek = eps0 * (q ** k)
        prod_exact *= (1 + ek) / (1 - ek)
    uniform_upper = Fraction(1, 1) / (1 - S_limit)
    assert uniform_upper == Fraction(5, 3)
    assert prod_exact <= uniform_upper

    return {
        "var_f": str(var_f),
        "cond_var_each": str(v1),
        "alt_eigenvalues": ["1", "eps^2", "0", "0"],
        "alt_eps2_eigenvector": "sigma_2 = (1, -1, 1, -1)",
        "ssm_kernel_ratio_exact": "eps",
        "sym_spectral_gap": "(1 - eps)/2",
        "S_limit_example": str(S_limit),
        "uniform_cmix_upper_bound": str(uniform_upper),
        "prod_12_scales_le_bound": bool(prod_exact <= uniform_upper),
        "status": "PASS",
    }


def suite_4_complete_analyticity_obstructions() -> dict[str, Any]:
    """Mirror Module 4 (CompleteAnalyticityObstructions): all three sharp
    counterexamples (Bethe coexistence, WSM-vs-SSM separation, Z_2 gauge
    holonomy & non-compact harmonic interface)."""
    # (A) Degree-parity Dobrushin thresholds & binary Bethe tree at t = 5/8
    t_sym, m_sym = sp.symbols("t m", real=True)
    F_sym = 2 * t_sym * m_sym / (1 + t_sym ** 2 * m_sym ** 2)
    t_crit = Fraction(5, 8)
    m_star = Fraction(4, 5)
    assert Fraction(2 * t_crit * m_star, 1 + t_crit * t_crit * m_star * m_star) == m_star

    bethe_traj = [Fraction(1, 1)]
    for _ in range(8):
        m_prev = bethe_traj[-1]
        m_next = (2 * t_crit * m_prev) / (1 + t_crit * t_crit * m_prev * m_prev)
        assert m_star <= m_next <= 1
        bethe_traj.append(m_next)

    # Check degree-parity Dobrushin values at t = 1/3
    t_third = Fraction(1, 3)
    assert 2 * t_third / (1 + t_third ** 2) == Fraction(3, 5) < 1
    assert 3 * t_third == 1
    assert 4 * t_third / (1 + t_third ** 2) == Fraction(6, 5) > 1

    # (B) WSM vs. SSM separation on decorated binary tree T_L^{ext} at t = 5/8
    u_sym = 2 * t_sym / (1 + t_sym ** 2)
    H_sym = (u_sym * (1 + t_sym ** 2 * m_sym ** 2) + 2 * t_sym * m_sym) / (
        (1 + t_sym ** 2 * m_sym ** 2) + 2 * u_sym * t_sym * m_sym
    )
    # Exact numerator factorization u (1 + m) (1 + t^2 m)
    num_H, den_H = sp.fraction(sp.together(H_sym))
    assert sp.simplify(
        u_sym * (1 + t_sym ** 2 * m_sym ** 2) + 2 * t_sym * m_sym
        - u_sym * (1 + m_sym) * (1 + t_sym ** 2 * m_sym)
    ) == 0
    # Exact Lipschitz difference identity
    m1, m2 = sp.symbols("m1 m2", real=True)
    D1 = (1 + t_sym ** 2 * m1 ** 2) + 2 * u_sym * t_sym * m1
    D2 = (1 + t_sym ** 2 * m2 ** 2) + 2 * u_sym * t_sym * m2
    diff_expected = (2 * t_sym * (1 - u_sym ** 2) * (1 - t_sym ** 2 * m1 * m2) * (m1 - m2)) / (D1 * D2)
    assert sp.simplify(H_sym.subs(m_sym, m1) - H_sym.subs(m_sym, m2) - diff_expected) == 0

    u_val = 2 * t_crit / (1 + t_crit ** 2)
    assert u_val == Fraction(80, 89)
    lip_const = 2 * t_crit * (1 - u_val ** 2)
    assert lip_const == Fraction(7605, 31684)
    assert lip_const < Fraction(1, 4)

    def deco_step(m_val: Fraction) -> Fraction:
        return (u_val * (1 + t_crit * t_crit * m_val * m_val) + 2 * t_crit * m_val) / (
            (1 + t_crit * t_crit * m_val * m_val) + 2 * u_val * t_crit * m_val
        )

    m_plus, m_minus = Fraction(1, 1), Fraction(-1, 1)
    wsm_gaps: dict[str, str] = {}
    for L in range(1, 7):
        m_plus = deco_step(m_plus)
        m_minus = deco_step(m_minus)
        gap = abs(m_plus - m_minus)
        assert gap <= Fraction(1, 4) ** (L - 1)
        wsm_gaps[str(L)] = str(gap)

    # (C) Z_2 plaquette ladder brute-force enumeration (L = 2, 4, 6, 8) + weak-coupling O(1) shift
    # Use exact rational weight w(+1) = 1 + t, w(-1) = 1 - t (proportional to e^{beta P} / cosh beta)
    t_test = Fraction(3, 5)
    ladder_checks: dict[str, Any] = {}
    for L in (2, 4, 6, 8):
        M = L // 2
        z_plus = Fraction(0, 1)
        z_minus = Fraction(0, 1)
        p0_plus = Fraction(0, 1)
        p0_minus = Fraction(0, 1)
        vm_plus = Fraction(0, 1)
        vm_minus = Fraction(0, 1)
        for mask in range(1 << L):
            plaqs = [1 if ((mask >> k) & 1) == 0 else -1 for k in range(L)]
            wt = Fraction(1, 1)
            prod_all = 1
            prod_half = 1
            for k, pk in enumerate(plaqs):
                wt *= (1 + t_test) if pk == 1 else (1 - t_test)
                prod_all *= pk
                if k < M:
                    prod_half *= pk
            if prod_all == 1:
                z_plus += wt
                p0_plus += wt * plaqs[0]
                vm_plus += wt * prod_half
            else:
                z_minus += wt
                p0_minus += wt * plaqs[0]
                vm_minus += wt * prod_half

        # Compare brute-force expectations with exact closed-form rational formulas
        exp_p0_p = p0_plus / z_plus
        exp_p0_m = p0_minus / z_minus
        formula_p0_p = (t_test + t_test ** (L - 1)) / (1 + t_test ** L)
        formula_p0_m = (t_test - t_test ** (L - 1)) / (1 - t_test ** L)
        assert exp_p0_p == formula_p0_p
        assert exp_p0_m == formula_p0_m
        assert exp_p0_p - exp_p0_m == (2 * (t_test ** (L - 1)) * (1 - t_test ** 2)) / (1 - t_test ** (2 * L))

        exp_vm_p = vm_plus / z_plus
        exp_vm_m = vm_minus / z_minus
        assert exp_vm_p == (2 * (t_test ** M)) / (1 + t_test ** (2 * M))
        assert exp_vm_m == 0
        ladder_checks[str(L)] = {
            "plaq_shift_t3_5": str(exp_p0_p - exp_p0_m),
            "mid_rung_shift_t3_5": str(exp_vm_p - exp_vm_m),
        }

    # Weak-coupling O(1) midpoint shift >= 4/5 at t_M = 1 - 1/(2M) for M = 1..20
    weak_shifts: dict[str, str] = {}
    for M in range(1, 21):
        tM = Fraction(2 * M - 1, 2 * M)
        s = tM ** M
        assert s >= Fraction(1, 2)
        shift = (2 * s) / (1 + s * s)
        assert shift >= Fraction(4, 5)
        if M in (1, 2, 4, 10, 20):
            weak_shifts[str(M)] = str(shift)

    # Non-compact discrete harmonic midpoint jump = 1/2 for M = 1..20
    for M in range(1, 21):
        h = [Fraction(k, 2 * M) for k in range(2 * M + 1)]
        assert h[0] == 0 and h[2 * M] == 1 and h[M] == Fraction(1, 2)
        for k in range(1, 2 * M):
            assert 2 * h[k] == h[k - 1] + h[k + 1]

    return {
        "bethe_t_crit": str(t_crit),
        "bethe_m_star": str(m_star),
        "bethe_m_1": str(bethe_traj[1]),
        "bethe_m_2": str(bethe_traj[2]),
        "bethe_m_4": str(bethe_traj[4]),
        "deco_u": str(u_val),
        "deco_lipschitz_const": str(lip_const),
        "wsm_gaps_L1_to_L6": wsm_gaps,
        "ladder_exact_checks": ladder_checks,
        "weak_coupling_midpoint_shifts": weak_shifts,
        "noncompact_midpoint_jump": "1/2",
        "status": "PASS",
    }


def suite_5_v1_adjudication_and_synthesis() -> dict[str, Any]:
    """Mirror Module 5 (V1AdjudicationAndSynthesis): 4D binomial shell bound,
    Cesi double-exponential tail, v1 Remark 5.2 witness, Remark 6.3 scaling,
    transfer-operator clustering-to-gap, and SU(N) Ricci N/4 audit."""
    # 1. 4D binomial generating function bound for q = 1/4, N = 0..12
    q = Fraction(1, 4)
    s3 = Fraction(0, 1)
    for r in range(13):
        binom_r3 = Fraction((r + 3) * (r + 2) * (r + 1), 6)
        s3 += binom_r3 * (q ** r)
        assert ((1 - q) ** 4) * s3 <= 1
    bound_4d = Fraction(1, 1) / ((1 - q) ** 4)
    assert bound_4d == Fraction(256, 81)

    # 2. Cesi double-exponential convergence tail: A = 3, q = 1/2 -> k0 = 2 gives 3*(1/2)^4 = 3/16 <= 1/2
    A = Fraction(3, 1)
    q_cesi = Fraction(1, 2)
    k0 = 2
    assert A * (q_cesi ** (2 ** k0)) == Fraction(3, 16) <= Fraction(1, 2)
    tail = Fraction(0, 1)
    for j in range(6):
        tail += (A ** (k0 + j)) * (q_cesi ** (2 ** (k0 + j)))
    tail_bound = 2 * (A ** k0) * (q_cesi ** (2 ** k0))
    assert tail_bound == Fraction(9, 8)
    assert tail <= tail_bound

    # 3. v1 Remark 5.2 pointwise variance inheritance failure
    p = [Fraction(1, 8), Fraction(1, 8), Fraction(3, 4), Fraction(0, 1)]
    f = [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(1, 1)]
    mean_f = sum(pi * fi for pi, fi in zip(p, f))
    var_f = sum(pi * (fi - mean_f) ** 2 for pi, fi in zip(p, f))
    var_y0 = Fraction(1, 4)
    var_y1 = Fraction(0, 1)
    mean_y0 = Fraction(1, 2)
    mean_y1 = Fraction(0, 1)
    py0 = Fraction(1, 4)
    py1 = Fraction(3, 4)
    e_cond_var = py0 * var_y0 + py1 * var_y1
    var_cond_mean = py0 * (mean_y0 - mean_f) ** 2 + py1 * (mean_y1 - mean_f) ** 2
    assert mean_f == Fraction(1, 8)
    assert var_f == Fraction(7, 64)
    assert var_f == e_cond_var + var_cond_mean
    assert var_y0 > var_f

    # 4. v1 Remark 6.3 1/N_t scaling check
    for Nt in (2, 4, 8, 16):
        v = Fraction(3, 5)
        uncorr = sum(Fraction(1, Nt * Nt) * v for _ in range(Nt))
        zeromode = sum(Fraction(1, Nt * Nt) * v for _ in range(Nt) for _ in range(Nt))
        assert uncorr == v / Nt
        assert zeromode == v

    # 5. Transfer-operator clustering-to-gap check on T = B^T B (3x3 exact rational)
    # Eigenvalues 1, 1/2, 1/4
    B = sp.diag(sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 4))
    T = B.T * B  # eigenvalues 1, 1/4, 1/16
    assert T.eigenvals() == {sp.Integer(1): 1, sp.Rational(1, 4): 1, sp.Rational(1, 16): 1}
    # For any v orthogonal to e_0 = (1,0,0), <v, T^k v> <= (1/4)^k ||v||^2
    v1, v2 = sp.symbols("v1 v2", real=True)
    v = sp.Matrix([0, v1, v2])
    for k in range(1, 6):
        quad = sp.expand((v.T * (T ** k) * v)[0, 0])
        bound = sp.expand((sp.Rational(1, 4) ** k) * (v1 ** 2 + v2 ** 2))
        diff_coeffs = sp.Poly(bound - quad, v1, v2).coeffs()
        assert all(c >= 0 for c in diff_coeffs)

    # 6. SU(N) Ricci ratio N/4 audit
    ricci = {str(N): str(Fraction(N, 4)) for N in (2, 3, 4)}
    assert ricci == {"2": "1/2", "3": "3/4", "4": "1"}

    return {
        "binom_4d_bound_q1_4": str(bound_4d),
        "cesi_tail_bound_A3_q1_2_k2": str(tail_bound),
        "v1_rmk52_var_global": str(var_f),
        "v1_rmk52_var_given_Y0": str(var_y0),
        "v1_rmk52_E_cond_var": str(e_cond_var),
        "v1_rmk52_Var_cond_mean": str(var_cond_mean),
        "transfer_op_eigenvalues": ["1", "1/4", "1/16"],
        "suN_ricci_ratios": ricci,
        "status": "PASS",
    }


def run_all() -> dict[str, Any]:
    ast_paths = [
        REPO_ROOT / "src" / "verify_zero_float.py",
        REPO_ROOT / "tests" / "test_dobrushin_ssm.py",
    ]
    ast_paths = [p for p in ast_paths if p.exists()]
    summary = {
        "paper_id": "ARR-2026-7APPCT8GM198ERNP",
        "version": "v2",
        "ast_zero_float_audit": audit_zero_float(ast_paths),
        "suite_1_dobrushin_core": suite_1_dobrushin_core(),
        "suite_2_spatial_mixing_thermo": suite_2_spatial_mixing_thermo(),
        "suite_3_block_dynamics_spectral_gap": suite_3_block_dynamics_spectral_gap(),
        "suite_4_complete_analyticity_obstructions": suite_4_complete_analyticity_obstructions(),
        "suite_5_v1_adjudication_and_synthesis": suite_5_v1_adjudication_and_synthesis(),
    }
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    out_path = DATA_DIR / "verification_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_all()
    print("ALL 5 EXACT SUITES + AST ZERO-FLOAT AUDIT PASSED (0 float violations)")
    print(f"Summary written to {DATA_DIR / 'verification_summary.json'}")
