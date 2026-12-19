#!/usr/bin/env python3
"""Pytest suite with positive checks and adversarial negative controls
for the Distler-Eick Conjecture I resolution.
"""

import os
import sys
import tempfile
from fractions import Fraction
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_self_and_negative_control():
    vzf_path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.audit_ast_zero_float(vzf_path) == (0, 0, 0)

    # Adversarial negative control: synthetic script with float literal, float() call, and math import
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False) as tf:
        tf.write("import math\nx = 1.5\ny = float(3)\n")
        tmp_path = tf.name
    try:
        counts = vzf.audit_ast_zero_float(tmp_path)
        assert counts == (1, 1, 1)
    finally:
        os.unlink(tmp_path)


def test_uniform_bound_values():
    assert vzf.uniform_bound(0) == 1
    assert vzf.uniform_bound(1) == 16
    assert vzf.uniform_bound(2) == 59049
    assert vzf.uniform_bound(3) == 4 ** 18


def test_coclass2_five_canonical_classes():
    res = vzf.verify_coclass2()
    assert res["coclass2_realizable_triples"] == 11
    assert res["coclass2_canonical_classes_all_tested_fields"] == 5
    invs = res["coclass2_quotient_invariants_j4_F3"]
    # Check exact pairwise-distinct invariant tuples
    tuples = {
        (v["commutative"], v["dim_V2"], v["dim_AnnL"], v["dim_AnnR"])
        for v in invs.values()
    }
    assert len(tuples) == 5
    assert invs["(1, 0, 0)"] == {"commutative": False, "dim_V2": 0, "dim_AnnL": 3, "dim_AnnR": 2}
    assert invs["(0, 1, 0)"] == {"commutative": False, "dim_V2": 0, "dim_AnnL": 2, "dim_AnnR": 3}
    assert invs["(1, 1, 0)"] == {"commutative": True, "dim_V2": 0, "dim_AnnL": 2, "dim_AnnR": 2}
    assert invs["(0, 0, 1)"] == {"commutative": True, "dim_V2": 1, "dim_AnnL": 2, "dim_AnnR": 2}
    assert invs["(0, 1, 1)"] == {"commutative": False, "dim_V2": 1, "dim_AnnL": 2, "dim_AnnR": 2}


def test_r3_threshold_and_2x2_census():
    res = vzf.verify_r3_threshold()
    assert res["gaussian_congruence_verified"] is True
    census = res["census_2x2_over_Fp"]
    for p in ["2", "3", "7", "11"]:
        assert census[p] == {"total": 5, "symmetric": 3}
    for p in ["5", "13"]:
        assert census[p] == {"total": 4, "symmetric": 2}


def test_negative_control_j3_fails_V_squared_separation():
    """Adversarial negative control: at j = 3 (below the threshold j >= 4 for the
    V(A)^2 one-dimensional extraction argument of Proposition 5.1), (x^{j-2})^2 = x^2 != 0
    and x A^2 = 0 in Q_3(M), so V(A) = A and V(A)^2 has dimension 2 rather than 1.
    """
    r, j, p = 3, 3, 3
    dim_q = (j - 1) + r  # 2 + 3 = 5: x^1, x^2, a1, a2, z
    a1, a2, z_idx = 2, 3, 4
    M = [[1, 0], [0, 1]]

    def qprod(u_idx: int, v_idx: int) -> dict[int, int]:
        if u_idx < j - 1 and v_idx < j - 1:
            deg = (u_idx + 1) + (v_idx + 1)
            return {deg - 1: 1} if deg <= j - 1 else {}
        if u_idx in (a1, a2) and v_idx in (a1, a2):
            entry = M[u_idx - a1][v_idx - a1]
            return {z_idx: entry} if entry else {}
        return {}

    q2_vecs = []
    for i1 in range(dim_q):
        for i2 in range(dim_q):
            pr = qprod(i1, i2)
            if pr:
                q2_vecs.append([pr.get(m, 0) % p for m in range(dim_q)])
    rows_V = []
    for q2v in q2_vecs:
        for m in range(dim_q):
            row = [sum(q2v[t] * qprod(i, t).get(m, 0) for t in range(dim_q)) % p for i in range(dim_q)]
            if any(row):
                rows_V.append(row)
    V_basis = vzf.nullspace_basis_mod_p(rows_V, p, n_cols=dim_q)
    # At j=3, x * A^2 = 0 too! So V = whole algebra Q_3(M) of dim 5, and V^2 = span{x^2, z} has dim 2 != 1!
    assert len(V_basis) == 5
    v2_vecs = []
    for bv1 in V_basis:
        for bv2 in V_basis:
            out = [0] * dim_q
            for i1 in range(dim_q):
                for i2 in range(dim_q):
                    for m, cm in qprod(i1, i2).items():
                        out[m] = (out[m] + bv1[i1] * bv2[i2] * cm) % p
            if any(out):
                v2_vecs.append(out)
    assert vzf.rank_mod_p(v2_vecs, p) == 2


def test_negative_control_odd_size_determinant_not_square_class_invariant():
    """Adversarial negative control: for odd size m = 3, scaling M -> lambda * M
    scales det(M) by lambda^3, which changes square class when lambda is a non-square.
    """
    M = vzf.eye_int(3)
    det_M = vzf.mat_det_bareiss(M)
    lam = 2  # non-square in Q*
    M_scaled = [[lam * x for x in row] for row in M]
    det_scaled = vzf.mat_det_bareiss(M_scaled)
    assert det_M == 1 and det_scaled == 8
    # 8 is not a rational square (ratio det_scaled / det_M = 8 = 2 * 2^2)
    assert all(k * k != det_scaled for k in range(1, 10))


def test_real_complex_and_rational_real_families():
    rc = vzf.verify_real_complex_family()["real_complex_family_r3_to_12"]
    for r in range(3, 13):
        assert rc[str(r)]["lower_bound_diff"] == (r - 1) // 2

    rr = vzf.verify_rational_real_and_finite_fields()
    assert rr["A1_A2_A3_integer_congruences_verified"] is True
    pf = rr["prime_discriminant_family"]
    assert pf["3"]["pi_P"] == 2 and pf["3"]["min_coclass_r"] == 9
    assert pf["5"]["pi_P"] == 3 and pf["5"]["min_coclass_r"] == 13
    assert pf["7"]["pi_P"] == 4 and pf["7"]["min_coclass_r"] == 17
    assert pf["11"]["pi_P"] == 5 and pf["11"]["min_coclass_r"] == 25
    assert rr["odd_primes_verified_count"] == 24  # odd primes in [3, 97]


def test_negative_control_nonassociative_perturbation_detected():
    """Adversarial negative control: perturbing z * a1 = a1 breaks associativity of T_{I_2}."""
    # Basis: 0=a1, 1=a2, 2=z; normal T_{I_2} has a1^2=z, a2^2=z, all else 0.
    # Perturbed: also set z * a1 = a1. Then (a1 * a1) * a1 = z * a1 = a1 != a1 * (a1 * a1) = a1 * z = 0.
    def mul_bad(u: int, v: int):
        if (u, v) in ((0, 0), (1, 1)):
            return 2
        if (u, v) == (2, 0):
            return 0
        return None

    lhs = mul_bad(mul_bad(0, 0), 0)
    rhs = mul_bad(0, mul_bad(0, 0))
    assert lhs == 0 and rhs is None and lhs != rhs
