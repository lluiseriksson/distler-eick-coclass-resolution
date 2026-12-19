#!/usr/bin/env python3
"""Independent 50-digit mpmath high-precision cross-check for the Distler-Eick
Conjecture I resolution (eigenvalues, inertia signatures, determinants, and
explicit algebraic congruences).
"""

import json
import sys
import mpmath as mp

mp.mp.dps = 50


def to_mp(M: list[list[int]]) -> mp.matrix:
    return mp.matrix([[mp.mpf(x) for x in row] for row in M])


def block_diag(blocks: list[list[list[int]]]) -> list[list[int]]:
    n = sum(len(b) for b in blocks)
    M = [[0] * n for _ in range(n)]
    off = 0
    for b in blocks:
        k = len(b)
        for i in range(k):
            for j in range(k):
                M[off + i][off + j] = b[i][j]
        off += k
    return M


def J_minus_I(n: int) -> list[list[int]]:
    return [[0 if i == j else 1 for j in range(n)] for i in range(n)]


def eye_int(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


H_MAT = [[0, 1], [1, 0]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_matrix_inertia_and_det(M: list[list[int]], exp_pos: int, exp_neg: int, exp_det: int) -> mp.mpf:
    A = to_mp(M)
    eigs, _ = mp.eigsy(A)
    n_pos = sum(1 for e in eigs if e > mp.mpf("1e-30"))
    n_neg = sum(1 for e in eigs if e < mp.mpf("-1e-30"))
    assert n_pos == exp_pos and n_neg == exp_neg, f"Signature mismatch: got ({n_pos},{n_neg}), expected ({exp_pos},{exp_neg})"
    det_eig = mp.mpf(1)
    for e in eigs:
        det_eig *= e
    err = abs(det_eig - mp.mpf(exp_det))
    assert err < mp.mpf("1e-40"), f"Determinant error too large: {err}"
    return err


def main() -> int:
    max_err = mp.mpf(0)

    # 1. Explicit complex congruence P^T H P = 2 I_2 at 50 digits
    P_c = mp.matrix([[mp.mpc(1, 0), mp.mpc(0, 1)], [mp.mpc(1, 0), mp.mpc(0, -1)]])
    H_c = mp.matrix([[0, 1], [1, 0]])
    res_c = P_c.T * H_c * P_c - mp.mpf(2) * mp.eye(2)
    for i in range(2):
        for j in range(2):
            err = abs(res_c[i, j])
            assert err < mp.mpf("1e-45")
            if err > max_err:
                max_err = err

    # 2. Real-vs-complex signature family M_{r,s} for 3 <= r <= 12
    rc_checked = 0
    for r in range(3, 13):
        m = r - 1
        for s in range(m // 2 + 1):
            blocks = [H_MAT] * s + ([eye_int(m - 2 * s)] if m - 2 * s > 0 else [])
            M = block_diag(blocks)
            err = check_matrix_inertia_and_det(M, m - s, s, (-1) ** s)
            if err > max_err:
                max_err = err
            rc_checked += 1

    # 3. Rational-vs-real explicit matrices A1, A2, A3 and real diagonal congruences
    A1 = [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    A2 = [[0, 0, 1, 1], [0, 1, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0]]
    A3 = [[0, 0, 1, 1], [0, 1, 0, 1], [1, 0, 0, 1], [1, 1, 1, 0]]
    for M, exp_det in [(A1, 1), (A2, 2), (A3, 3)]:
        err = check_matrix_inertia_and_det(M, 2, 2, exp_det)
        if err > max_err:
            max_err = err

    # Explicit real congruences Q_k^T A_k Q_k = diag(1, 1, -1, -1)
    s2 = mp.sqrt(2)
    s3 = mp.sqrt(3)
    Q1 = to_mp([[1, 0, -1, 0], [0, 1, 0, 1], [0, 1, 0, -1], [1, 0, 1, 0]]) * mp.diag([1 / s2, 1 / s2, 1 / s2, 1 / s2])
    Q2 = to_mp([[0, 1, -1, -1], [1, 0, 0, 0], [0, 1, 1, -1], [0, 0, 0, 1]]) * mp.diag([1, 1 / s2, 1 / s2, 1 / s2])
    Q3 = to_mp([[0, 0, 0, 1], [1, -1, -1, 1], [0, 0, 1, -2], [0, 1, 1, -1]]) * mp.diag([1, 1, 1, 1 / s3])
    # Note Q3^T A3 Q3 = diag(1, -1, 1, -1)
    targets = [
        (Q1, A1, mp.diag([1, 1, -1, -1])),
        (Q2, A2, mp.diag([1, 1, -1, -1])),
        (Q3, A3, mp.diag([1, -1, 1, -1])),
    ]
    for Q, A, tgt in targets:
        diff = Q.T * to_mp(A) * Q - tgt
        for i in range(4):
            for j in range(4):
                err = abs(diff[i, j])
                assert err < mp.mpf("1e-45")
                if err > max_err:
                    max_err = err

    # 4. Prime-discriminant family E_{P, 1} and E_{P, p} for P in {3, 5, 7}
    ep_checked = 0
    for P_val in [3, 5, 7]:
        E1 = block_diag([H_MAT] * (P_val + 1))
        err = check_matrix_inertia_and_det(E1, P_val + 1, P_val + 1, 1)
        if err > max_err:
            max_err = err
        ep_checked += 1
        for q in range(2, P_val + 1):
            if not is_prime(q):
                continue
            if q == 2:
                Eq = block_diag([block_diag([J_minus_I(3), eye_int(1)])] + [H_MAT] * (P_val - 1))
            else:
                Eq = block_diag([block_diag([J_minus_I(q + 1), H_MAT])] + [H_MAT] * (P_val - q) + [eye_int(q - 1)])
            err = check_matrix_inertia_and_det(Eq, P_val + 1, P_val + 1, q)
            if err > max_err:
                max_err = err
            ep_checked += 1

    print(json.dumps({
        "dps": mp.mp.dps,
        "rc_matrices_checked": rc_checked,
        "ep_matrices_checked": ep_checked,
        "max_residual": mp.nstr(max_err, 6),
        "status": "HP_ALL_PASS",
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
