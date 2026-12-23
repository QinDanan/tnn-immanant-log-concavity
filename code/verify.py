"""Independent exact-arithmetic verification for:
Real-Rootedness of Mixed Principal-Minor Polynomials and Immanant Log-Concavity
for Totally Nonnegative Matrices.

Verifies in exact rational arithmetic (fractions.Fraction and sympy):
  1. Lemma 1 (Planar-Network Noncrossing Matching & Fourier Domination) for m = 2..6.
  2. Lemma 2 (Jacobi Complementary Minor Reduction & General Slice Domination) and
     Lemma 3 (Parseval Identity, S_{U,V} >= 0, and exact Desnanot-Jacobi constant term
     S_{empty,empty} > 0) for n = 3..6.
  3. Main Theorem (Corner Schur-Complement Decomposition, Strict Root Interlacing,
     and n Distinct Strictly Negative Roots via exact Sturm root counting) for n = 1..6.
  4. Corollary 2 (Borcea-Branden TNN Log-Concavity E_k(A)^2 >= E_{k-1}(A) E_{k+1}(A))
     for strictly TP and boundary singular TNN matrices up to n = 6.
  5. Proposition 1 (Structural Obstructions):
     (a) Exact symbolic n = 4 negative monomial -8*a*c*d*f in 3*c_1^2 - 8*c_0*c_2;
     (b) Exact 3 x 3 TNN matrix A_3 whose homogenized det(x_0 A_3 + diag(x_1, x_2, x_3))
         has Hessian(d/dx_0) with signature (2, 2) and det = 136 (non-Lorentzian,
         hence non-real-stable).

Also writes a structured JSON certificate (`borcea_branden_tnn_certificate.json`)
when invoked with `--write-certificate <path>`.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import comb
import random
import sympy as sp

SEED = 20261212


def det_frac(M):
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [row[:] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = A[r][col] / pv
                for c in range(col + 1, n):
                    A[r][c] -= factor * A[col][c]
    return det


def inv_frac(M):
    n = len(M)
    A = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                factor = A[r][col]
                A[r] = [A[r][c] - factor * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def rand_strictly_tp(n, rng):
    """Generate a random n x n strictly TP matrix over Q via Loewner bidiagonal factorization."""
    M = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            t = Fraction(rng.randint(1, 3), rng.randint(1, 3))
            for c in range(n):
                M[i][c] += t * M[i - 1][c]
    for i in range(n):
        d = Fraction(rng.randint(1, 3), rng.randint(1, 2))
        for c in range(n):
            M[i][c] *= d
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            t = Fraction(rng.randint(1, 3), rng.randint(1, 3))
            for r in range(n):
                M[r][i] += t * M[r][i - 1]
    return M


def rand_boundary_tnn(n, rng):
    """Generate a random singular/boundary TNN matrix over Q (some Loewner weights = 0)."""
    M = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            t = Fraction(0) if rng.random() < 0.4 else Fraction(rng.randint(1, 3), rng.randint(1, 2))
            for c in range(n):
                M[i][c] += t * M[i - 1][c]
    for i in range(n):
        d = Fraction(0) if (i == n - 1 and rng.random() < 0.5) else Fraction(rng.randint(1, 3), 1)
        for c in range(n):
            M[i][c] *= d
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            t = Fraction(0) if rng.random() < 0.4 else Fraction(rng.randint(1, 3), rng.randint(1, 2))
            for r in range(n):
                M[r][i] += t * M[r][i - 1]
    return M


def submat(A, idxs):
    return [[A[i][j] for j in idxs] for i in idxs]


def all_subsets(lst):
    out = []
    for k in range(len(lst) + 1):
        out.extend(combinations(lst, k))
    return out


def principal_dets(A):
    n = len(A)
    return {frozenset(s): det_frac(submat(A, s)) for s in all_subsets(range(n))}


def schur_complement_00(A):
    n = len(A)
    a00 = A[0][0]
    return [[A[i][j] - A[i][0] * A[0][j] / a00 for j in range(1, n)] for i in range(1, n)]


def eta_coeffs(A, B):
    """Return exact coefficient list [c_0, c_1, ..., c_n] of eta(tA, B)."""
    n = len(A)
    dA = principal_dets(A)
    dB = principal_dets(B)
    all_idx = frozenset(range(n))
    coeffs = [Fraction(0)] * (n + 1)
    for I in dA:
        coeffs[len(I)] += dA[I] * dB[all_idx - I]
    return coeffs


def verify_lemma_1(rng):
    print("[1/5] Exact rational check: Lemma 1 (m = 2..6)")
    summary = {}
    for m in range(2, 7):
        trials = 4 if m <= 5 else 2
        min_gap = None
        for _ in range(trials):
            C = rand_strictly_tp(m, rng)
            dC = principal_dets(C)
            M = list(range(1, m - 1))
            for T in all_subsets(M):
                Tset = frozenset(T)
                Xhat = Fraction(0)
                Yhat = Fraction(0)
                for P in all_subsets(M):
                    Pset = frozenset(P)
                    McP = frozenset(M) - Pset
                    sgn = -1 if (len(Pset & Tset) % 2 == 1) else 1
                    Xhat += sgn * dC[Pset | {m - 1}] * dC[McP | {0}]
                    Yhat += sgn * dC[Pset] * dC[McP | {0, m - 1}]
                Z, W = (Xhat, Yhat) if m % 2 == 0 else (Yhat, Xhat)
                # 1-indexed i = p+1; i even <=> p odd
                sigma = -1 if (sum(1 for p in T if p % 2 == 1) % 2 == 1) else 1
                gap = sigma * Z - abs(W)
                assert gap >= 0, f"Lemma 1 failed at m={m}, T={T}, gap={gap}"
                min_gap = gap if min_gap is None else min(min_gap, gap)
        summary[str(m)] = {"trials": trials, "min_exact_gap": str(min_gap)}
        print(f"  m={m}: PASS ({trials} trials, all T), min exact gap = {float(min_gap):.6e}")
    return summary


def verify_lemma_2_and_3(rng):
    print("[2/5] Exact rational check: Lemma 2 (Jacobi identity + domination) & Lemma 3 (Parseval + S_{U,V} >= 0)")
    summary = {}
    for n in range(3, 7):
        trials = 3 if n <= 5 else 1
        min_l2 = None
        min_suv = None
        jacobi_checks = 0
        for _ in range(trials):
            A = rand_strictly_tp(n, rng)
            B = rand_strictly_tp(n, rng)
            dA = principal_dets(A)
            dB = principal_dets(B)
            M = list(range(1, n - 1))
            Mset = frozenset(M)

            # Verify exact non-principal Jacobi identity Eq. (5): det((JA^{-1}J)_{I,K}) = det(A_{K^c,I^c})/det(A)
            if n <= 4:
                invA = inv_frac(A)
                detA = dA[frozenset(range(n))]
                JinvAJ = [[((-1) ** (i + j)) * invA[i][j] for j in range(n)] for i in range(n)]
                all_idx = set(range(n))
                for k_sz in range(1, n):
                    for I_t in combinations(range(n), k_sz):
                        for K_t in combinations(range(n), k_sz):
                            lhs_j = det_frac([[JinvAJ[i][j] for j in K_t] for i in I_t])
                            Kc = sorted(all_idx - set(K_t))
                            Ic = sorted(all_idx - set(I_t))
                            rhs_j = det_frac([[A[i][j] for j in Ic] for i in Kc]) / detA
                            assert lhs_j == rhs_j, f"Non-principal Jacobi Eq.(5) mismatch at n={n}, I={I_t}, K={K_t}"

            # Verify exact Desnanot-Jacobi identity Eq. (8) on both sides for B
            M_list = sorted(Mset)
            dj_lhs = dB[Mset | {0}] * dB[Mset | {n - 1}] - dB[Mset] * dB[frozenset(range(n))]
            r_rows1 = [0] + M_list
            c_cols1 = M_list + [n - 1]
            r_rows2 = M_list + [n - 1]
            c_cols2 = [0] + M_list
            dj_rhs = (
                det_frac([[B[i][j] for j in c_cols1] for i in r_rows1])
                * det_frac([[B[i][j] for j in c_cols2] for i in r_rows2])
            )
            assert dj_lhs == dj_rhs and dj_lhs > 0, f"Desnanot-Jacobi Eq.(8) mismatch at n={n}"

            # Verify exact constant term formula S_{empty,empty}(A,B) > 0
            s_const_formula = (
                A[0][0] * A[n - 1][n - 1] * dB[Mset | {0}] * dB[Mset | {n - 1}]
                - dA[frozenset({0, n - 1})] * dB[Mset] * dB[frozenset(range(n))]
            )
            assert s_const_formula > 0, "Constant term S_{empty,empty} not strictly positive!"

            for U in all_subsets(M):
                Uset = frozenset(U)
                Uc = Mset - Uset
                for V in all_subsets(U):
                    Vset = frozenset(V)
                    D = sorted(Uset - Vset)
                    r = len(D)

                    # Direct check of Jacobi reduction identity in Lemma 2 (for n <= 5)
                    if n <= 5:
                        Wall = sorted([0] + list(Vset) + D + [n - 1])
                        Aprime = submat(A, Wall)
                        detAprime = det_frac(Aprime)
                        invAprime = inv_frac(Aprime)
                        k_all = len(Wall)
                        Binv = [
                            [((-1) ** (i + j)) * invAprime[i][j] for j in range(k_all)]
                            for i in range(k_all)
                        ]
                        pos_map = {orig: idx for idx, orig in enumerate(Wall)}
                        C_idxs = [pos_map[0]] + [pos_map[d] for d in D] + [pos_map[n - 1]]
                        Cmat = submat(Binv, C_idxs)
                        dC = principal_dets(Cmat)
                        m_c = r + 2
                        for P in all_subsets(D):
                            Pset = frozenset(P)
                            DcP = frozenset(D) - Pset
                            P_in_C = frozenset(D.index(x) + 1 for x in Pset)
                            DcP_in_C = frozenset(D.index(x) + 1 for x in DcP)
                            lhs_X = dA[Vset | Pset | {n - 1}] * dA[Vset | DcP | {0}]
                            rhs_X = (detAprime ** 2) * dC[DcP_in_C | {0}] * dC[P_in_C | {m_c - 1}]
                            lhs_Y = dA[Vset | Pset] * dA[Vset | DcP | {0, n - 1}]
                            rhs_Y = (detAprime ** 2) * dC[DcP_in_C | {0, m_c - 1}] * dC[P_in_C]
                            assert lhs_X == rhs_X and lhs_Y == rhs_Y, "Jacobi reduction identity mismatch!"
                            jacobi_checks += 1

                    # Direct S_{U,V}(A, B)
                    suv_direct = Fraction(0)
                    for P in all_subsets(D):
                        Pset = frozenset(P)
                        DcP = frozenset(D) - Pset
                        XA = dA[Vset | Pset | {n - 1}] * dA[Vset | DcP | {0}]
                        XB = dB[Uc | Pset | {n - 1}] * dB[Uc | DcP | {0}]
                        YA = dA[Vset | Pset] * dA[Vset | DcP | {0, n - 1}]
                        YB = dB[Uc | Pset] * dB[Uc | DcP | {0, n - 1}]
                        suv_direct += XA * XB - YA * YB
                    if r % 2 == 1:
                        suv_direct = -suv_direct
                    if len(Uset) == 0 and len(Vset) == 0:
                        assert suv_direct == s_const_formula, "Constant term formula mismatch!"
                    assert suv_direct >= 0, f"Lemma 3 failed at n={n}, U={U}, V={V}"
                    min_suv = suv_direct if min_suv is None else min(min_suv, suv_direct)

                    # Parseval sum + Lemma 2 domination
                    suv_parseval = Fraction(0)
                    for T in all_subsets(D):
                        Tset = frozenset(T)
                        cnt_odd_j = sum(1 for idx, elem in enumerate(D) if (idx % 2 == 0) and (elem in Tset))
                        sigma = -1 if (cnt_odd_j % 2 == 1) else 1
                        XVA, YVA, XUB, YUB = Fraction(0), Fraction(0), Fraction(0), Fraction(0)
                        for P in all_subsets(D):
                            Pset = frozenset(P)
                            DcP = frozenset(D) - Pset
                            sgn = -1 if (len(Pset & Tset) % 2 == 1) else 1
                            XVA += sgn * dA[Vset | Pset | {n - 1}] * dA[Vset | DcP | {0}]
                            YVA += sgn * dA[Vset | Pset] * dA[Vset | DcP | {0, n - 1}]
                            XUB += sgn * dB[Uc | Pset | {n - 1}] * dB[Uc | DcP | {0}]
                            YUB += sgn * dB[Uc | Pset] * dB[Uc | DcP | {0, n - 1}]
                        if r % 2 == 0:
                            ZA, WA, ZB, WB = XVA, YVA, XUB, YUB
                        else:
                            ZA, WA, ZB, WB = YVA, XVA, YUB, XUB
                        gA = sigma * ZA - abs(WA)
                        gB = sigma * ZB - abs(WB)
                        assert gA >= 0 and gB >= 0, f"Lemma 2 failed at n={n}, V={V}, D={D}, T={T}"
                        min_l2 = min(gA, gB) if min_l2 is None else min(min_l2, gA, gB)
                        suv_parseval += (sigma * ZA) * (sigma * ZB) - WA * WB
                    suv_parseval /= Fraction(2 ** r)
                    assert suv_parseval == suv_direct, "Parseval identity mismatch!"
        summary[str(n)] = {
            "trials": trials,
            "jacobi_id_checks": jacobi_checks,
            "min_lemma2_gap": str(min_l2),
            "min_suv": str(min_suv),
        }
        print(
            f"  n={n}: PASS ({trials} trials, jacobi_id_checks={jacobi_checks}), "
            f"min L2 gap = {float(min_l2):.6e}, min exact S_{{U,V}} = {float(min_suv):.6e}"
        )
    return summary


def verify_main_theorem_and_interlacing(rng):
    print("[3/5] Exact Sturm real-root & strict interlacing check: Theorem 1 (n = 1..6)")
    t = sp.Symbol("t")
    summary = {}
    for n in range(1, 7):
        trials = 4 if n <= 5 else 2
        for _ in range(trials):
            A = rand_strictly_tp(n, rng)
            B = rand_strictly_tp(n, rng)
            c_eta = eta_coeffs(A, B)
            poly_eta = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * t**k for k, c in enumerate(c_eta)), t)

            # Exact Sturm count of distinct roots in (-oo, 0)
            n_neg = poly_eta.count_roots(-sp.oo, 0)
            assert n_neg == n, f"Expected {n} negative real roots, got {n_neg}"
            assert sp.gcd(poly_eta, poly_eta.diff()).degree() == 0, "Repeated root detected!"

            if n >= 2:
                A1 = submat(A, list(range(1, n)))
                B1 = submat(B, list(range(1, n)))
                A_sc = schur_complement_00(A)
                B_sc = schur_complement_00(B)
                c_f = eta_coeffs(A1, B_sc)
                c_g = eta_coeffs(A_sc, B1)
                # Exact Schur decomposition identity: eta(tA,B) = b11*f(t) + t*a11*g(t)
                for k in range(n + 1):
                    lhs = c_eta[k]
                    rhs = (B[0][0] * c_f[k] if k < n else Fraction(0)) + (A[0][0] * c_g[k - 1] if k >= 1 else Fraction(0))
                    assert lhs == rhs, f"Schur decomposition mismatch at n={n}, k={k}"

                poly_f = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * t**k for k, c in enumerate(c_f)), t)
                poly_g = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * t**k for k, c in enumerate(c_g)), t)
                roots_f = sorted(sp.real_roots(poly_f))
                roots_g = sorted(sp.real_roots(poly_g))
                assert len(roots_f) == n - 1 and len(roots_g) == n - 1
                # Verify strict interlacing: beta_1 < alpha_1 < beta_2 < ... < beta_{n-1} < alpha_{n-1} < 0
                for j in range(n - 1):
                    assert roots_g[j] < roots_f[j], "Interlacing failed: beta_j >= alpha_j"
                    if j + 1 < n - 1:
                        assert roots_f[j] < roots_g[j + 1], "Interlacing failed: alpha_j >= beta_{j+1}"
                assert roots_f[-1] < 0
        summary[str(n)] = {"trials": trials, "sturm_distinct_negative_roots": n, "strict_interlacing": True}
        print(f"  n={n}: PASS ({trials} strictly TP pairs, exact Sturm count={n}, strict interlacing verified)")
    return summary


def verify_corollary_log_concavity(rng):
    print("[4/5] Exact rational check: Corollary 2 E_k(A)^2 >= E_{k-1}(A) E_{k+1}(A) (TP + singular boundary TNN)")
    summary = {}
    for n in range(2, 7):
        tp_trials = 5 if n <= 5 else 2
        bd_trials = 5 if n <= 5 else 2
        for kind, gen, n_tr in [("strictly TP", rand_strictly_tp, tp_trials), ("boundary TNN", rand_boundary_tnn, bd_trials)]:
            for _ in range(n_tr):
                A = gen(n, rng)
                c = eta_coeffs(A, A)
                E = [c[k] / Fraction(comb(n, k)) for k in range(n + 1)]
                for k in range(1, n):
                    diff = E[k] * E[k] - E[k - 1] * E[k + 1]
                    assert diff >= 0, f"Log-concavity failed for {kind} at n={n}, k={k}, diff={diff}"
        summary[str(n)] = {"strictly_tp_trials": tp_trials, "boundary_tnn_trials": bd_trials}
        print(f"  n={n}: PASS ({tp_trials} strictly TP + {bd_trials} boundary TNN matrices)")
    return summary


def verify_structural_obstructions():
    print("[5/5] Exact symbolic check: Proposition 1 (Structural Obstructions)")
    # (a) n = 4 negative monomial in 48*(E_1^2 - E_0*E_2) = 3*c_1^2 - 8*c_0*c_2
    a, b, c, d, e, f = sp.symbols("a b c d e f")

    def L(n, i, val):
        M = sp.eye(n)
        M[i, i - 1] = val
        return M

    def U(n, i, val):
        M = sp.eye(n)
        M[i - 1, i] = val
        return M

    A4 = L(4, 3, a) * L(4, 2, b) * L(4, 1, c) * U(4, 1, d) * U(4, 2, e) * U(4, 3, f)

    def pdet(M, idx):
        if not idx:
            return sp.Integer(1)
        return M.extract(list(idx), list(idx)).det()

    all_idx = set(range(4))
    c_poly = [sp.Integer(0)] * 5
    for k in range(5):
        for I in combinations(range(4), k):
            Ic = tuple(sorted(all_idx - set(I)))
            c_poly[k] += pdet(A4, I) * pdet(A4, Ic)

    expr = sp.expand(3 * c_poly[1] ** 2 - 8 * c_poly[0] * c_poly[2])
    poly_expr = sp.Poly(expr, a, b, c, d, e, f)
    neg_terms = [(mon, int(coeff)) for mon, coeff in poly_expr.terms() if coeff < 0]
    assert neg_terms == [((1, 0, 1, 1, 0, 1), -8)], f"Unexpected negative terms: {neg_terms}"
    print("  (a) n=4 bidiagonal expansion: PASS (3*c_1^2 - 8*c_0*c_2 contains exact negative monomial -8*a*c*d*f)")

    # (b) n = 3 TNN matrix A_3 where det(x_0*A_3 + diag(x_1, x_2, x_3)) is non-Lorentzian & non-real-stable
    A3 = sp.Matrix([[1, 1, 2], [2, 3, 6], [0, 2, 5]])
    for k in range(1, 4):
        for rows in combinations(range(3), k):
            for cols in combinations(range(3), k):
                assert A3.extract(list(rows), list(cols)).det() >= 0, "A3 is not TNN!"
    x0, x1, x2, x3 = sp.symbols("x0 x1 x2 x3")
    f_hom = sp.expand((x0 * A3 + sp.diag(x1, x2, x3)).det())
    H = sp.hessian(sp.diff(f_hom, x0), (x0, x1, x2, x3))
    assert H == sp.Matrix([[6, 6, 10, 2], [6, 0, 5, 3], [10, 5, 0, 1], [2, 3, 1, 0]])
    assert H.det() == 136
    lam = sp.Symbol("lam")
    cp = sp.Poly(H.charpoly(lam).as_expr(), lam)
    n_pos = cp.count_roots(0, sp.oo)
    n_neg = cp.count_roots(-sp.oo, 0)
    assert n_pos == 2 and n_neg == 2, f"Expected signature (2,2), got ({n_pos},{n_neg})"
    print("  (b) n=3 TNN witness A_3: PASS (all minors >= 0, det(H) = 136, exact Hessian signature = (2, 2))")

    return {
        "n4_negative_monomial": {"expression": "3*c_1^2 - 8*c_0*c_2", "monomial": "-8*a*c*d*f", "total_terms": len(poly_expr.terms())},
        "n3_non_lorentzian_witness": {
            "matrix": [[1, 1, 2], [2, 3, 6], [0, 2, 5]],
            "all_minors_nonnegative": True,
            "hessian_df_dx0": [[6, 6, 10, 2], [6, 0, 5, 3], [10, 5, 0, 1], [2, 3, 1, 0]],
            "hessian_det": 136,
            "hessian_signature": [2, 2],
        },
    }


def main():
    parser = argparse.ArgumentParser(description="Verify Borcea-Branden TNN real-rootedness and immanant log-concavity.")
    parser.add_argument("--write-certificate", type=str, default=None, help="Optional path to write JSON certificate.")
    args = parser.parse_args()

    rng = random.Random(SEED)
    print("=== Borcea-Branden TNN Immanant Log-Concavity & Two-Matrix Real-Rootedness Verification ===")
    cert = {"seed": SEED, "status": "PASS"}
    # Explicit 2x2 non-principal Jacobi Eq.(5) check: A = [[1,2],[3,7]], I={1}, K={2}
    A2 = [[Fraction(1), Fraction(2)], [Fraction(3), Fraction(7)]]
    invA2 = inv_frac(A2)
    B2 = [[((-1) ** (i + j)) * invA2[i][j] for j in range(2)] for i in range(2)]
    assert B2 == [[Fraction(7), Fraction(2)], [Fraction(3), Fraction(1)]]
    assert B2[0][1] == A2[0][1] / det_frac(A2) == Fraction(2)
    cert["non_principal_jacobi_2x2"] = {"matrix": [[1, 2], [3, 7]], "JAinvJ_12": "2", "A_KcIc_over_detA": "2"}
    cert["lemma_1"] = verify_lemma_1(rng)
    cert["lemma_2_and_3"] = verify_lemma_2_and_3(rng)
    cert["theorem_1"] = verify_main_theorem_and_interlacing(rng)
    cert["corollary_2"] = verify_corollary_log_concavity(rng)
    cert["proposition_1"] = verify_structural_obstructions()
    print("ALL 5/5 EXACT RATIONAL, SYMBOLIC & STURM VERIFICATION CHECKS PASSED WITH ZERO ERRORS.")

    if args.write_certificate:
        with open(args.write_certificate, "w", encoding="utf-8") as fh:
            json.dump(cert, fh, indent=2)


if __name__ == "__main__":
    main()
