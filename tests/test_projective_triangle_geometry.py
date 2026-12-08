"""Pytest verification suite for:
Exact Projective Incidence, Triangle Centers, and Conic Geometry.

Strictly AST-audited for zero floats, zero complex literals, zero '/' or '/=' operators,
and zero negative exponents across BOTH scripts/verify_zero_float.py and this test file.
"""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT.joinpath("scripts")) not in sys.path:
    sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res_verifier = vzf.audit_zero_float_ast(ROOT.joinpath("scripts", "verify_zero_float.py"))
    res_tests = vzf.audit_zero_float_ast(Path(__file__))
    assert res_verifier["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res_tests["status"] == "ZERO_FLOAT_AST_CLEAN"


def test_projective_incidence_exact() -> None:
    res = vzf.verify_section2_projective_incidence()
    assert all(res.values())
    # Concrete integer check of Pascal's Mystic Hexagram on X^2 + Y^2 = Z^2 for t = (0, 1, 2, 3, 5, 7)
    ts = [0, 1, 2, 3, 5, 7]

    def chord(s: int, t: int) -> tuple[int, int, int]:
        return (1 - s * t, s + t, -(1 + s * t))

    X = vzf.cross3(chord(ts[0], ts[1]), chord(ts[3], ts[4]))
    Y = vzf.cross3(chord(ts[1], ts[2]), chord(ts[4], ts[5]))
    Z = vzf.cross3(chord(ts[2], ts[3]), chord(ts[5], ts[0]))
    assert vzf.det3(X, Y, Z) == 0


def test_euler_feuerbach_inequalities_exact() -> None:
    res = vzf.verify_section3_euler_feuerbach_inequalities()
    assert all(res.values())
    # Concrete integer Feuerbach Pythagorean witness at (t1, t2, t3) = (-2, 0, 3):
    t1, t2, t3 = -2, 0, 3
    e1, e2, e3 = t1 + t2 + t3, t1 * t2 + t2 * t3 + t3 * t1, t1 * t2 * t3
    D = (1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1)
    R4 = -(1 + t1**2) * (1 + t2**2) * (1 + t3**2)
    Pe, Qe = e1 + 3 * e3, 3 + e2
    assert R4 - 8 * D == -(Pe**2 + Qe**2)
    assert (Qe**2 - Pe**2) ** 2 + (2 * Pe * Qe) ** 2 == (R4 - 8 * D) ** 2


def test_lemoine_brocard_steiner_marden_kiepert_exact() -> None:
    res = vzf.verify_section4_lemoine_brocard_steiner_marden_kiepert()
    assert all(res.values())
    # Concrete 3-4-5 right triangle Brocard-Weitzenbock deficit:
    a, b, c = 3, 4, 5
    h16 = 2 * (a**2 * b**2 + b**2 * c**2 + c**2 * a**2) - (a**4 + b**4 + c**4)
    assert h16 == 576  # 16 * 6^2
    assert (a**2 + b**2 + c**2) ** 2 - 3 * h16 == 2 * ((a**2 - b**2) ** 2 + (b**2 - c**2) ** 2 + (c**2 - a**2) ** 2)


def test_morley_napoleon_fermat_viviani_vanaubel_exact() -> None:
    res = vzf.verify_section5_morley_napoleon_fermat_viviani_vanaubel()
    assert all(res.values())
    # Concrete Van Aubel check on asymmetric integer quad (0,0), (4,1), (5,6), (-1,3):
    Q1, Q2, Q3, Q4 = (0, 0), (4, 1), (5, 6), (-1, 3)
    ip, im = (1, 1), (1, -1)
    M1 = vzf.c_add(vzf.c_mul(ip, Q1), vzf.c_mul(im, Q2))
    M2 = vzf.c_add(vzf.c_mul(ip, Q2), vzf.c_mul(im, Q3))
    M3 = vzf.c_add(vzf.c_mul(ip, Q3), vzf.c_mul(im, Q4))
    M4 = vzf.c_add(vzf.c_mul(ip, Q4), vzf.c_mul(im, Q1))
    d13 = vzf.c_sub(M1, M3)
    d24 = vzf.c_sub(M2, M4)
    assert vzf.c_norm2(d13) == vzf.c_norm2(d24)
    assert d13[0] * d24[0] + d13[1] * d24[1] == 0


def test_simson_heron_erdos_stewart_leibniz_exact() -> None:
    res = vzf.verify_section6_simson_heron_erdos_stewart_leibniz()
    assert all(res.values())
    # Concrete Erdos-Mordell single-square Bankoff check on A=(0,0), B=(6,0), C=(2,5), P=(3,2):
    bx, by, cx, cy, px, py = 6, 0, 2, 5, 3, 2
    a2 = (bx - cx) ** 2 + (by - cy) ** 2
    b2 = cx**2 + cy**2
    c2 = bx**2 + by**2
    R1_2 = px**2 + py**2
    tPAB = bx * py - by * px
    tPAC = px * cy - py * cx
    sq = (bx**2 + by**2) * (cx * px + cy * py) - (cx**2 + cy**2) * (bx * px + by * py)
    assert a2 * b2 * c2 * R1_2 - (b2 * tPAB + c2 * tPAC) ** 2 == sq**2
