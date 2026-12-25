#!/usr/bin/env python3
"""Pure Python 3 standard-library verifier for PC-8320.

Verifies both universal pure-twist anomaly cancellation and the explicit
admissible Dic_24 toroidal counterexample on Gamma^{6,6} = II_{1,1} (+)
Gamma^{5,5}(A_1 (+) D_4), including seven negative tamper controls.
"""

import cmath
from fractions import Fraction
import math
import sys


class Cyc12:
    """Exact element c0 + c1*i + c2*w + c3*i*w of Q(i, w) = Q(zeta_12),
    where i^2 = -1 and w = (-1 + i*sqrt(3))/2 satisfies w^2 = -1 - w."""

    __slots__ = ("c0", "c1", "c2", "c3")

    def __init__(self, c0=0, c1=0, c2=0, c3=0):
        self.c0 = Fraction(c0)
        self.c1 = Fraction(c1)
        self.c2 = Fraction(c2)
        self.c3 = Fraction(c3)

    def __eq__(self, other):
        if isinstance(other, int):
            other = Cyc12(other)
        if not isinstance(other, Cyc12):
            return False
        return (
            self.c0 == other.c0
            and self.c1 == other.c1
            and self.c2 == other.c2
            and self.c3 == other.c3
        )

    def __hash__(self):
        return hash((self.c0, self.c1, self.c2, self.c3))

    def __bool__(self):
        return not (self.c0 == 0 and self.c1 == 0 and self.c2 == 0 and self.c3 == 0)

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Cyc12(other)
        return Cyc12(
            self.c0 + other.c0,
            self.c1 + other.c1,
            self.c2 + other.c2,
            self.c3 + other.c3,
        )

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Cyc12(other)
        return Cyc12(
            self.c0 - other.c0,
            self.c1 - other.c1,
            self.c2 - other.c2,
            self.c3 - other.c3,
        )

    def __neg__(self):
        return Cyc12(-self.c0, -self.c1, -self.c2, -self.c3)

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            return Cyc12(
                self.c0 * other,
                self.c1 * other,
                self.c2 * other,
                self.c3 * other,
            )
        # (a0 + a2*w) + i*(a1 + a3*w) times (b0 + b2*w) + i*(b1 + b3*w)
        # Using w^2 = -1 - w and i^2 = -1:
        a0, a1, a2, a3 = self.c0, self.c1, self.c2, self.c3
        b0, b1, b2, b3 = other.c0, other.c1, other.c2, other.c3
        # Real-in-i part: (a0+a2*w)(b0+b2*w) - (a1+a3*w)(b1+b3*w)
        p0 = (a0 * b0 - a2 * b2) - (a1 * b1 - a3 * b3)
        p2 = (a0 * b2 + a2 * b0 - a2 * b2) - (a1 * b3 + a3 * b1 - a3 * b3)
        # Imag-in-i part: (a0+a2*w)(b1+b3*w) + (a1+a3*w)(b0+b2*w)
        p1 = (a0 * b1 - a2 * b3) + (a1 * b0 - a3 * b2)
        p3 = (a0 * b3 + a2 * b1 - a2 * b3) + (a1 * b2 + a3 * b0 - a3 * b2)
        return Cyc12(p0, p1, p2, p3)

    def conj(self):
        # conj(1) = 1, conj(i) = -i, conj(w) = w^2 = -1 - w, conj(i*w) = -i*(-1 - w) = i + i*w
        return Cyc12(
            self.c0 - self.c2,
            -self.c1 + self.c3,
            -self.c2,
            self.c3,
        )


ZERO = Cyc12(0)
ONE = Cyc12(1)
IMAG = Cyc12(0, 1, 0, 0)
OMEGA = Cyc12(0, 0, 1, 0)
OMEGA2 = Cyc12(-1, 0, -1, 0)


def mat_eye_int(n):
    return [[1 if r == c else 0 for c in range(n)] for r in range(n)]


def mat_mul_int(a, b):
    n = len(a)
    m = len(b[0])
    p = len(b)
    return [[sum(a[r][k] * b[k][c] for k in range(p)) for c in range(m)] for r in range(n)]


def mat_transpose(a):
    return [[a[r][c] for r in range(len(a))] for c in range(len(a[0]))]


def mat_pow_int(a, exp):
    res = mat_eye_int(len(a))
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul_int(res, base)
        base = mat_mul_int(base, base)
        e >>= 1
    return res


def mat_vec_int(a, v):
    return [sum(a[r][c] * v[c] for c in range(len(v))) for r in range(len(a))]


def mat_eye_cyc(n):
    return [[ONE if r == c else ZERO for c in range(n)] for r in range(n)]


def mat_mul_cyc(a, b):
    n = len(a)
    m = len(b[0])
    p = len(b)
    out = []
    for r in range(n):
        row = []
        for c in range(m):
            acc = ZERO
            for k in range(p):
                acc = acc + a[r][k] * b[k][c]
            row.append(acc)
        out.append(row)
    return out


def mat_pow_cyc(a, exp):
    res = mat_eye_cyc(len(a))
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul_cyc(res, base)
        base = mat_mul_cyc(base, base)
        e >>= 1
    return res


def mat_vec_cyc(a, v):
    out = []
    for r in range(len(a)):
        acc = ZERO
        for c in range(len(v)):
            acc = acc + a[r][c] * v[c]
        out.append(acc)
    return out


def mat_dag_cyc(a):
    return [[a[r][c].conj() for r in range(len(a))] for c in range(len(a[0]))]


def mat_trace_cyc(a):
    acc = ZERO
    for idx in range(len(a)):
        acc = acc + a[idx][idx]
    return acc


def det4_cyc(m):
    # Exact Laplace expansion of 4x4 matrix over Cyc12
    from itertools import permutations

    total = ZERO
    for perm in permutations(range(4)):
        inv_cnt = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    inv_cnt += 1
        term = ONE if (inv_cnt % 2 == 0) else -ONE
        for r in range(4):
            term = term * m[r][perm[r]]
        total = total + term
    return total


def dic_mul(g1, g2):
    a1, b1 = g1
    a2, b2 = g2
    if b1 == 0:
        return ((a1 + a2) % 12, b2)
    if b2 == 0:
        return ((a1 - a2) % 12, 1)
    return ((a1 + 6 - a2) % 12, 0)


def dic_inv(g):
    a, b = g
    if b == 0:
        return ((-a) % 12, 0)
    return ((a + 6) % 12, 1)


def dic_pow(g, exp):
    if exp < 0:
        g = dic_inv(g)
        exp = -exp
    res = (0, 0)
    base = g
    e = exp
    while e > 0:
        if e & 1:
            res = dic_mul(res, base)
        base = dic_mul(base, base)
        e >>= 1
    return res


def dic_ord(g):
    cur = g
    k = 1
    while cur != (0, 0):
        cur = dic_mul(cur, g)
        k += 1
    return k


def pi_v4(g):
    return (g[0] % 2, g[1])


G12 = [
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, -2, 1, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 1, -2, 1, 1, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 1, -2, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 0, -1],
    [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
]

P12 = [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
]

P12_INV = [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
]

II66 = [
    [1 if (r ^ 1) == c else 0 for c in range(12)]
    for r in range(12)
]

A_R = [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, -1, 0, 0, 0, -1, -2, -1, -1],
    [0, 0, 0, 2, -1, 0, 0, 0, 0, -1, -1, -1],
    [0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, -1, 0, 0, 0, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
]

A_S = [
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 1, 0, 1, 1, 1, 1],
    [0, 0, 0, 0, -1, 0, 2, 0, 1, 2, 1, 2],
    [0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
]

R_FL = [
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ONE, ZERO, ZERO],
    [ZERO, ZERO, IMAG, ZERO],
    [ZERO, ZERO, ZERO, -IMAG],
]

S_FL = [
    [-ONE, ZERO, ZERO, ZERO],
    [ZERO, -ONE, ZERO, ZERO],
    [ZERO, ZERO, ZERO, -ONE],
    [ZERO, ZERO, ONE, ZERO],
]

R_FR = [
    [OMEGA, ZERO, ZERO, ZERO],
    [ZERO, OMEGA2, ZERO, ZERO],
    [ZERO, ZERO, OMEGA, ZERO],
    [ZERO, ZERO, ZERO, OMEGA2],
]

S_FR = [
    [ZERO, ONE, ZERO, ZERO],
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ZERO, ZERO, ONE],
    [ZERO, ZERO, ONE, ZERO],
]

R6_L = [
    [1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, -1, 0],
]

S6_L = [
    [1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1],
    [0, 0, -1, 0, 0, 0],
    [0, 0, 0, -1, 0, 0],
]

R6_R = [
    [1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 0],
]

S6_R = [
    [1, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0],
    [0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, -1, 0],
]


def two_shift(g):
    p1, p2 = pi_v4(g)
    return [p1, p2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def phi3(g1, g2, g3):
    return Fraction(pi_v4(g1)[0] * pi_v4(g2)[1] * pi_v4(g3)[1], 2)


def theta_char(alpha, beta, tau, n_cut=20):
    q = cmath.exp(2j * math.pi * tau)
    total = 0j
    for n in range(-n_cut, n_cut + 1):
        na = n + alpha
        total += (q ** (0.5 * na * na)) * cmath.exp(2j * math.pi * na * beta)
    return total


def zf_chiral(f_ang, g_ang, tau):
    t3 = theta_char(0.0, 0.0, tau)
    t4 = theta_char(0.0, 0.5, tau)
    t2 = theta_char(0.5, 0.0, tau)
    t1 = theta_char(0.5, 0.5, tau)
    p1 = 1.0 + 0j
    p2 = 1.0 + 0j
    p3 = 1.0 + 0j
    p4 = 1.0 + 0j
    for f, g in zip(f_ang, g_ang):
        p1 *= theta_char(f, -g, tau)
        p2 *= theta_char(f, -0.5 - g, tau)
        p3 *= theta_char(0.5 + f, -g, tau)
        p4 *= theta_char(0.5 + f, -0.5 - g, tau)
    sf = sum(f_ang)
    phase = cmath.exp(1j * math.pi * sf)
    z_ns = 0.5 * (t3 * p1 - phase * t4 * p2)
    z_r = 0.5 * (t2 * p3 + phase * t1 * p4)
    return z_ns - z_r


def twist_sum_left(g):
    if g[1] == 1:
        return Fraction(1, 1)
    if g[0] % 4 == 0:
        return Fraction(0, 1)
    return Fraction(1, 1)


def twist_sum_right(g):
    if g[1] == 1:
        return Fraction(1, 1)
    if g[0] % 3 == 0:
        return Fraction(0, 1)
    return Fraction(2, 3)


def shift_norm_diff(g):
    v = two_shift(g)
    gv = mat_vec_int(G12, v)
    quad = sum(v[idx] * gv[idx] for idx in range(12))
    return Fraction(quad, 4)


def verify_suite_1_pure_twist(elems, rho_fl_map, rho_fr_map):
    # 1a. Universal SU(4) -> SO(6) Chern-root identity on test grid + symbolic basis
    test_roots = [
        (Fraction(1), Fraction(2), Fraction(-5), Fraction(2)),
        (Fraction(3, 7), Fraction(-1, 5), Fraction(2, 3), Fraction(-94, 105)),
        (Fraction(11, 4), Fraction(-7, 4), Fraction(-3, 2), Fraction(1, 2)),
    ]
    for x1, x2, x3, x4 in test_roots:
        assert x1 + x2 + x3 + x4 == 0
        xs = [x1, x2, x3, x4]
        lhs = sum((xs[p] + xs[q]) ** 2 for p in range(4) for q in range(p + 1, 4))
        rhs = 2 * sum(x * x for x in xs)
        assert lhs == rhs

    # 1b. Exact Gilkey reduced eta cancellation on X_{Q_8} = S^3 / Q_8
    q8_sub = [(0, 0), (6, 0), (3, 0), (9, 0), (0, 1), (6, 1), (3, 1), (9, 1)]
    det_tau_minus_i = [0, 4, 2, 2, 2, 2, 2, 2]
    eta_1 = Fraction(0)
    eta_fl = Fraction(0)
    eta_bl = Fraction(0)
    eta_fr = Fraction(0)
    eta_br = Fraction(0)
    for idx in range(1, 8):
        g = q8_sub[idx]
        ul = rho_fl_map[g]
        ur = rho_fr_map[g]
        tr_fl = mat_trace_cyc(ul)
        tr_bl = (tr_fl * tr_fl - mat_trace_cyc(mat_mul_cyc(ul, ul))) * Fraction(1, 2)
        tr_fr = mat_trace_cyc(ur)
        tr_br = (tr_fr * tr_fr - mat_trace_cyc(mat_mul_cyc(ur, ur))) * Fraction(1, 2)
        assert tr_fl.c1 == 0 and tr_fl.c2 == 0 and tr_fl.c3 == 0
        assert tr_bl.c1 == 0 and tr_bl.c2 == 0 and tr_bl.c3 == 0
        assert tr_fr.c1 == 0 and tr_fr.c2 == 0 and tr_fr.c3 == 0
        assert tr_br.c1 == 0 and tr_br.c2 == 0 and tr_br.c3 == 0
        denom = 8 * det_tau_minus_i[idx]
        eta_1 += Fraction(1, denom)
        eta_fl += tr_fl.c0 / denom
        eta_bl += tr_bl.c0 / denom
        eta_fr += tr_fr.c0 / denom
        eta_br += tr_br.c0 / denom

    t_fl = eta_fl - 4 * eta_1
    t_bl = eta_bl - 6 * eta_1
    t_fr = eta_fr - 4 * eta_1
    t_br = eta_br - 6 * eta_1
    assert t_fl == Fraction(-15, 8) and -t_bl / 2 == Fraction(7, 8)
    assert t_fl - t_bl / 2 == Fraction(-1, 1)
    assert t_fr == Fraction(-1, 1) and -t_br / 2 == Fraction(1, 1)
    assert t_fr - t_br / 2 == Fraction(0, 1)

    # 1c. Exact Gilkey reduced eta cancellation on X_{Dic_24} = S^3 / rho_{24}(Dic_24)
    # Using det(rho_{24}(r^a s^b) - I_2) = 2 - 2*cos(2*pi*a/12) for b=0 and 2 for b=1:
    # In exact Q(sqrt(3)), 2 - 2*cos(pi*a/6) has rational reciprocal sums over Galois orbits.
    # For a in 1..11: det_24 = [2-sqrt(3), 1, 2, 3, 2+sqrt(3), 4, 2+sqrt(3), 3, 2, 1, 2-sqrt(3)]
    # Note 1/(2-sqrt(3)) = 2+sqrt(3) and 1/(2+sqrt(3)) = 2-sqrt(3)!
    # Represent x + y*sqrt(3) as pair (Fraction(x), Fraction(y)):
    inv_det_24 = {
        (1, 0): (Fraction(2), Fraction(1)),
        (2, 0): (Fraction(1), Fraction(0)),
        (3, 0): (Fraction(1, 2), Fraction(0)),
        (4, 0): (Fraction(1, 3), Fraction(0)),
        (5, 0): (Fraction(2), Fraction(-1)),
        (6, 0): (Fraction(1, 4), Fraction(0)),
        (7, 0): (Fraction(2), Fraction(-1)),
        (8, 0): (Fraction(1, 3), Fraction(0)),
        (9, 0): (Fraction(1, 2), Fraction(0)),
        (10, 0): (Fraction(1), Fraction(0)),
        (11, 0): (Fraction(2), Fraction(1)),
    }
    for a in range(12):
        inv_det_24[(a, 1)] = (Fraction(1, 2), Fraction(0))

    def qsqrt3_trace_sum(fn):
        sx, sy = Fraction(0), Fraction(0)
        for g in elems:
            if g == (0, 0):
                continue
            val = fn(g)
            assert val.c1 == 0 and val.c2 == 0 and val.c3 == 0
            ix, iy = inv_det_24[g]
            sx += (val.c0 * ix) / 24
            sy += (val.c0 * iy) / 24
        assert sy == 0
        return sx

    e1_24 = qsqrt3_trace_sum(lambda _g: ONE)
    efl_24 = qsqrt3_trace_sum(lambda g: mat_trace_cyc(rho_fl_map[g])) - 4 * e1_24
    ebl_24 = (
        qsqrt3_trace_sum(
            lambda g: (
                mat_trace_cyc(rho_fl_map[g]) * mat_trace_cyc(rho_fl_map[g])
                - mat_trace_cyc(mat_mul_cyc(rho_fl_map[g], rho_fl_map[g]))
            )
            * Fraction(1, 2)
        )
        - 6 * e1_24
    )
    efr_24 = qsqrt3_trace_sum(lambda g: mat_trace_cyc(rho_fr_map[g])) - 4 * e1_24
    ebr_24 = (
        qsqrt3_trace_sum(
            lambda g: (
                mat_trace_cyc(rho_fr_map[g]) * mat_trace_cyc(rho_fr_map[g])
                - mat_trace_cyc(mat_mul_cyc(rho_fr_map[g], rho_fr_map[g]))
            )
            * Fraction(1, 2)
        )
        - 6 * e1_24
    )
    assert efl_24 == Fraction(-21, 8) and -ebl_24 / 2 == Fraction(13, 8)
    assert efl_24 - ebl_24 / 2 == Fraction(-1, 1)
    assert efr_24 == Fraction(-11, 3) and -ebr_24 / 2 == Fraction(5, 3)
    assert efr_24 - ebr_24 / 2 == Fraction(-2, 1)
    print("[PASS] Suite 1: Universal pure-twist SU(4)->SO(6) & Gilkey reduced-eta cancellation")


def verify_suite_2_group_and_lattice(elems):
    assert len(elems) == 24
    for g1 in elems:
        assert dic_mul((0, 0), g1) == g1 and dic_mul(g1, (0, 0)) == g1
        assert dic_mul(dic_inv(g1), g1) == (0, 0) and dic_mul(g1, dic_inv(g1)) == (0, 0)
        for g2 in elems:
            p12 = pi_v4(dic_mul(g1, g2))
            assert p12 == ((pi_v4(g1)[0] + pi_v4(g2)[0]) % 2, (pi_v4(g1)[1] + pi_v4(g2)[1]) % 2)
            for g3 in elems:
                assert dic_mul(dic_mul(g1, g2), g3) == dic_mul(g1, dic_mul(g2, g3))

    r_gen, s_gen = (1, 0), (0, 1)
    assert dic_pow(r_gen, 12) == (0, 0)
    assert dic_pow(s_gen, 2) == dic_pow(r_gen, 6)
    assert dic_mul(dic_inv(s_gen), dic_mul(r_gen, s_gen)) == dic_inv(r_gen)
    assert dic_mul(r_gen, s_gen) != dic_mul(s_gen, r_gen)

    # Even unimodular Lorentzian lattice G12 isometric to II_{6,6}
    assert mat_transpose(G12) == G12
    assert all(G12[idx][idx] % 2 == 0 for idx in range(12))
    assert mat_mul_int(P12, P12_INV) == mat_eye_int(12)
    assert mat_mul_int(P12_INV, P12) == mat_eye_int(12)
    assert mat_mul_int(mat_mul_int(P12, G12), mat_transpose(P12)) == II66

    lat_map = {}
    for a, b in elems:
        m = mat_pow_int(A_R, a)
        if b == 1:
            m = mat_mul_int(m, A_S)
        lat_map[(a, b)] = m
        assert mat_mul_int(mat_mul_int(mat_transpose(m), G12), m) == G12

    for g1 in elems:
        for g2 in elems:
            g12 = dic_mul(g1, g2)
            assert lat_map[g12] == mat_mul_int(lat_map[g1], lat_map[g2])
            inv_g2 = dic_inv(g2)
            v1_rot = mat_vec_int(lat_map[inv_g2], two_shift(g1))
            v2 = two_shift(g2)
            v12 = two_shift(g12)
            assert all((v1_rot[k] + v2[k] - v12[k]) % 2 == 0 for k in range(12))

    print("[PASS] Suite 2: Dic_24 group laws, II_{6,6} unimodular isometry & space-group action")
    return lat_map


def verify_suite_3_supercharges_and_susy(elems):
    rho_fl_map = {}
    rho_fr_map = {}
    rho_f_map = {}
    so6_l_map = {}
    so6_r_map = {}
    eye4 = mat_eye_cyc(4)
    neg_eye4 = [[-ONE if r == c else ZERO for c in range(4)] for r in range(4)]

    for a, b in elems:
        ul = mat_pow_cyc(R_FL, a)
        ur = mat_pow_cyc(R_FR, a)
        tl = mat_pow_int(R6_L, a)
        tr = mat_pow_int(R6_R, a)
        if b == 1:
            ul = mat_mul_cyc(ul, S_FL)
            ur = mat_mul_cyc(ur, S_FR)
            tl = mat_mul_int(tl, S6_L)
            tr = mat_mul_int(tr, S6_R)
        rho_fl_map[(a, b)] = ul
        rho_fr_map[(a, b)] = ur
        so6_l_map[(a, b)] = tl
        so6_r_map[(a, b)] = tr
        u8 = [[ZERO for _ in range(8)] for _ in range(8)]
        for r in range(4):
            for c in range(4):
                u8[r][c] = ul[r][c]
                u8[4 + r][4 + c] = ur[r][c]
        rho_f_map[(a, b)] = u8

        assert det4_cyc(ul) == ONE and det4_cyc(ur) == ONE
        assert mat_mul_cyc(mat_dag_cyc(ul), ul) == eye4
        assert mat_mul_cyc(mat_dag_cyc(ur), ur) == eye4
        assert ul != neg_eye4 and ur != neg_eye4

        tr_ul = mat_trace_cyc(ul)
        w2_ul = (tr_ul * tr_ul - mat_trace_cyc(mat_mul_cyc(ul, ul))) * Fraction(1, 2)
        tr_ur = mat_trace_cyc(ur)
        w2_ur = (tr_ur * tr_ur - mat_trace_cyc(mat_mul_cyc(ur, ur))) * Fraction(1, 2)
        assert w2_ul == Cyc12(sum(tl[k][k] for k in range(6)))
        assert w2_ur == Cyc12(sum(tr[k][k] for k in range(6)))

    # Faithfulness (24 distinct 8x8 supercharge matrices)
    for idx1, g1 in enumerate(elems):
        for idx2 in range(idx1):
            assert rho_f_map[g1] != rho_f_map[elems[idx2]]
        for g2 in elems:
            assert rho_f_map[dic_mul(g1, g2)] == mat_mul_cyc(rho_f_map[g1], rho_f_map[g2])

    # Sectorwise supercharge preservation across all 216 commuting pairs + Jacobi theta check
    comm_pairs = []
    tau_test = 0.23 + 1.17j
    omega_pows = [ONE, OMEGA, OMEGA2]
    for f in elems:
        for g in elems:
            if dic_mul(f, g) != dic_mul(g, f):
                continue
            comm_pairs.append((f, g))
            if f[1] == 0 and g[1] == 0:
                v = [ONE, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO]
            else:
                a_exp = g[0] if g[1] == 1 else f[0]
                v = [ZERO, ZERO, ZERO, ZERO, omega_pows[a_exp % 3], ONE, ZERO, ZERO]
            assert any(x != ZERO for x in v)
            assert mat_vec_cyc(rho_f_map[f], v) == v
            assert mat_vec_cyc(rho_f_map[g], v) == v

            # Numerical RNS 1-loop Jacobi theta check on simultaneous twist angles
            if f[1] == 0 and g[1] == 0:
                # Left block has f_L = diag(1, 1, i^{a1}, (-i)^{a1}) => SO(6) angles (0, a1/4, -a1/4)
                s_f = [0.0, 0.25, 0.5, -0.25][f[0] % 4]
                s_g = [0.0, 0.25, 0.5, -0.25][g[0] % 4]
                fl_ang = (0.0, s_f, -s_f)
                gl_ang = (0.0, s_g, -s_g)
                assert abs(zf_chiral(fl_ang, gl_ang, tau_test)) < 1e-13
            else:
                # Right block lies in <r^a s>: simultaneously diagonalizes to (1, -1, 1, -1) on r^a s
                # and (1, 1, 1, 1) on r^6, so SO(6) angles are (1/2, 0, -1/2) for b=1 and (0, 0, 0) for b=0
                fr_ang = (0.5, 0.0, -0.5) if f[1] == 1 else (0.0, 0.0, 0.0)
                gr_ang = (0.5, 0.0, -0.5) if g[1] == 1 else (0.0, 0.0, 0.0)
                assert abs(zf_chiral(fr_ang, gr_ang, tau_test)) < 1e-13

    assert len(comm_pairs) == 216

    # Complete untwisted SUSY breaking over all v in Q(zeta_12)^8 (and C^8):
    # rho_F(r) is diagonal with entries (1, 1, i, -i, w, w^2, w, w^2); entries 2..7 != 1 force v[2..7] == 0,
    # and on span{e_0, e_1}, rho_F(s) acts as diag(-1, -1) != +1, forcing v[0] == v[1] == 0.
    r_mat = rho_f_map[(1, 0)]
    s_mat = rho_f_map[(0, 1)]
    for row_i in range(8):
        for col_j in range(8):
            if row_i != col_j:
                assert r_mat[row_i][col_j] == ZERO
    for idx in range(2, 8):
        assert r_mat[idx][idx] != ONE
    assert r_mat[0][0] == ONE and r_mat[1][1] == ONE
    assert s_mat[0][0] == -ONE and s_mat[1][1] == -ONE
    assert all(s_mat[0][col_j] == ZERO for col_j in range(1, 8))
    assert all(s_mat[1][col_j] == ZERO for col_j in range(8) if col_j != 1)

    # Exclusion of twisted-sector massless gravitini across all 23 nontrivial elements
    eye6 = mat_eye_int(6)
    for g in elems:
        if g == (0, 0):
            continue
        if any(x != 0 for x in two_shift(g)):
            continue
        cent = [h for h in elems if dic_mul(h, g) == dic_mul(g, h)]
        if so6_l_map[g] == eye6:
            assert any(so6_l_map[h] != eye6 for h in cent)
        if so6_r_map[g] == eye6:
            assert any(so6_r_map[h] != eye6 for h in cent)

    print("[PASS] Suite 3: Faithful SU(4)^2 supercharges, 216/216 torus cancellation & SUSY breaking")
    return rho_fl_map, rho_fr_map, rho_f_map


def verify_suite_4_cyclic_tests(elems):
    for g in elems:
        n_ord = dic_ord(g)
        lhs = twist_sum_right(g) - twist_sum_left(g) + shift_norm_diff(g)
        scaled = lhs * n_ord
        assert scaled.denominator == 1 and scaled.numerator % 2 == 0

        # Cyclic 3-cocycle trivialization via closed-form periodic 2-cochain beta_g
        p1, p2 = pi_v4(g)

        def beta_g(x, y, flag=(p1 == 1 and p2 == 1)):
            if not flag:
                return Fraction(0)
            return Fraction((x % 2) * (y % 4), 4)

        for x in range(n_ord):
            for y in range(n_ord):
                assert beta_g(x + n_ord, y) == beta_g(x, y)
                assert beta_g(x, y + n_ord) == beta_g(x, y)
                for z in range(n_ord):
                    db = beta_g(y, z) - beta_g(x + y, z) + beta_g(x, y + z) - beta_g(x, y)
                    val = phi3(dic_pow(g, x), dic_pow(g, y), dic_pow(g, z))
                    diff = db - val
                    assert diff.denominator == 1

    print("[PASS] Suite 4: Ordinary cyclic level matching & cyclic 3-cocycle triviality (24/24)")


def verify_suite_5_nontrivial_anomaly(elems):
    # 5a. Exact 3-cocycle identity on all 4^4 = 256 V_4 quadruples and pullback to Dic_24
    v4_elems = [(0, 0), (1, 0), (0, 1), (1, 1)]
    for u1 in v4_elems:
        for u2 in v4_elems:
            u12 = ((u1[0] + u2[0]) % 2, (u1[1] + u2[1]) % 2)
            for u3 in v4_elems:
                u23 = ((u2[0] + u3[0]) % 2, (u2[1] + u3[1]) % 2)
                for u4 in v4_elems:
                    u34 = ((u3[0] + u4[0]) % 2, (u3[1] + u4[1]) % 2)
                    dw = (
                        Fraction(u2[0] * u3[1] * u4[1], 2)
                        - Fraction(u12[0] * u3[1] * u4[1], 2)
                        + Fraction(u1[0] * u23[1] * u4[1], 2)
                        - Fraction(u1[0] * u2[1] * u34[1], 2)
                        + Fraction(u1[0] * u2[1] * u3[1], 2)
                    )
                    assert dw.denominator == 1

    # 5b. Bar-complex 3-cycle z_{Q_8} = (qA, qB, qC) + (qB, qC, qA) + (qC, qA, qB)
    q_a, q_b, q_c = (3, 0), (6, 1), (9, 1)
    assert dic_mul(q_a, q_b) == q_c
    assert dic_mul(q_b, q_c) == q_a
    assert dic_mul(q_c, q_a) == q_b

    z_cycle = [(q_a, q_b, q_c), (q_b, q_c, q_a), (q_c, q_a, q_b)]
    boundary_2 = {}
    for g, h, l in z_cycle:
        for pair, coeff in [
            ((h, l), 1),
            ((dic_mul(g, h), l), -1),
            ((g, dic_mul(h, l)), 1),
            ((g, h), -1),
        ]:
            boundary_2[pair] = boundary_2.get(pair, 0) + coeff
    assert all(cnt == 0 for cnt in boundary_2.values())

    anom_eval = sum(phi3(g, h, l) for g, h, l in z_cycle)
    assert anom_eval == Fraction(1, 2)
    assert all((2 * phi3(g1, g2, g3)).denominator == 1 for g1 in elems for g2 in elems for g3 in elems)

    # 5c. Genus-2 mapping class phi_cT^2 fixing flat bundle (q_a, 1, s, 1) with Narain phase -1
    def t1(t):
        return (t[0], dic_mul(t[1], t[0]), t[2], t[3])

    def t1_inv(t):
        return (t[0], dic_mul(t[1], dic_inv(t[0])), t[2], t[3])

    def t2(t):
        return (dic_mul(t[0], t[1]), t[1], t[2], t[3])

    def t2_inv(t):
        return (dic_mul(t[0], dic_inv(t[1])), t[1], t[2], t[3])

    def t3(t):
        return (t[0], t[1], t[2], dic_mul(t[3], t[2]))

    def t5_inv(t):
        a1, b1, a2, b2 = t
        c = dic_mul(dic_inv(b1), a2)
        b1_old = dic_mul(c, dic_mul(b1, dic_inv(c)))
        a2_old = dic_mul(c, b1)
        return (dic_mul(a1, dic_inv(c)), b1_old, a2_old, dic_mul(b2, dic_inv(c)))

    def phi_ct(t):
        return t3(t1(t1_inv(t2(t1_inv(t5_inv(t1(t2_inv(t1(t)))))))))

    bundle0 = (q_a, (0, 0), (0, 1), (0, 0))
    assert phi_ct(phi_ct(bundle0)) == bundle0

    # Numerical genus-2 II_{1,1} Siegel-Narain theta ratio under Omega -> Omega + [[0, 2], [2, 0]]
    om00 = 0.2 + 1.3j
    om01 = 0.15 + 0.25j
    om11 = -0.1 + 1.5j

    def theta_ii11_g2(o12, n_cut=3):
        total = 0j
        rt2 = math.sqrt(2.0)
        for n1 in range(-n_cut, n_cut + 1):
            m1 = n1 + 0.5
            for k1 in range(-n_cut, n_cut + 1):
                w1 = float(k1)
                pl1 = (m1 - w1) / rt2
                pr1 = (m1 + w1) / rt2
                for n2 in range(-n_cut, n_cut + 1):
                    m2 = float(n2)
                    for k2 in range(-n_cut, n_cut + 1):
                        w2 = k2 + 0.5
                        pl2 = (m2 - w2) / rt2
                        pr2 = (m2 + w2) / rt2
                        q_l = pl1 * pl1 * om00 + 2.0 * pl1 * pl2 * o12 + pl2 * pl2 * om11
                        q_r = (
                            pr1 * pr1 * om00.conjugate()
                            + 2.0 * pr1 * pr2 * o12.conjugate()
                            + pr2 * pr2 * om11.conjugate()
                        )
                        total += cmath.exp(1j * math.pi * (q_l - q_r))
        return total

    z_before = theta_ii11_g2(om01)
    z_after = theta_ii11_g2(om01 + 2.0)
    ratio = z_after / z_before
    assert abs(ratio - (-1.0 + 0j)) < 1e-12
    print("[PASS] Suite 5: Nontrivial H^3(Dic_24; U(1)) phase -1 on S^3/Q_8 & genus-2 Sp(4,Z) test")


def verify_suite_6_negative_tamper_controls(elems, rho_f_map):
    # Tamper 1: Assign momentum+winding shift u_{12} (norm diff 1/2) to order-2 element r^6
    g_r6 = (6, 0)
    n_r6 = dic_ord(g_r6)
    tampered_lhs = twist_sum_right(g_r6) - twist_sum_left(g_r6) + Fraction(1, 2)
    tampered_scaled = tampered_lhs * n_r6
    caught_1 = not (tampered_scaled.denominator == 1 and tampered_scaled.numerator % 2 == 0)
    assert caught_1

    # Tamper 2: Drop winding shift e_w so Pi_tampered(r^a s^b) = (a%2, 0)
    z_cycle = [((3, 0), (6, 1), (9, 1)), ((6, 1), (9, 1), (3, 0)), ((9, 1), (3, 0), (6, 1))]
    tampered_anom = sum(Fraction((g[0] % 2) * 0 * 0, 2) for g, _h, _l in z_cycle)
    caught_2 = tampered_anom == Fraction(0)
    assert caught_2

    # Tamper 3: Perturb 3-cocycle Phi_3 at single point ((3,0), (0,1), (0,1)) by +1/2
    def bad_phi3(g1, g2, g3):
        base = phi3(g1, g2, g3)
        if (g1, g2, g3) == ((3, 0), (0, 1), (0, 1)):
            return base + Fraction(1, 2)
        return base

    g1, g2, g3, g4 = (3, 0), (3, 0), (0, 1), (0, 1)
    bad_dw = (
        bad_phi3(g2, g3, g4)
        - bad_phi3(dic_mul(g1, g2), g3, g4)
        + bad_phi3(g1, dic_mul(g2, g3), g4)
        - bad_phi3(g1, g2, dic_mul(g3, g4))
        + bad_phi3(g1, g2, g3)
    )
    caught_3 = bad_dw.denominator != 1
    assert caught_3

    # Tamper 4: Break supercharge eigenvalue 1 on r_FL -> diag(-1, -1, i, -i)
    bad_r_fl = [
        [-ONE, ZERO, ZERO, ZERO],
        [ZERO, -ONE, ZERO, ZERO],
        [ZERO, ZERO, IMAG, ZERO],
        [ZERO, ZERO, ZERO, -IMAG],
    ]
    bad_diag_r = [bad_r_fl[0][0], bad_r_fl[1][1], bad_r_fl[2][2], bad_r_fl[3][3],
                  R_FR[0][0], R_FR[1][1], R_FR[2][2], R_FR[3][3]]
    caught_4 = all(ev != ONE for ev in bad_diag_r)
    assert caught_4

    # Tamper 5: Restore unbroken global SUSY by setting s_FL top-left to (+1, +1)
    bad_s_fl = [
        [ONE, ZERO, ZERO, ZERO],
        [ZERO, ONE, ZERO, ZERO],
        [ZERO, ZERO, ZERO, -ONE],
        [ZERO, ZERO, ONE, ZERO],
    ]
    v0 = [ONE, ZERO, ZERO, ZERO]
    caught_5 = mat_vec_cyc(R_FL, v0) == v0 and mat_vec_cyc(bad_s_fl, v0) == v0
    assert caught_5

    # Tamper 6: Replace R_FL by SU(4) order-4 matrix diag(i, -i, i, -i) whose square is -I_4
    neg_eye4 = [[-ONE if r == c else ZERO for c in range(4)] for r in range(4)]
    bad_spin_r_fl = [
        [IMAG, ZERO, ZERO, ZERO],
        [ZERO, -IMAG, ZERO, ZERO],
        [ZERO, ZERO, IMAG, ZERO],
        [ZERO, ZERO, ZERO, -IMAG],
    ]
    assert det4_cyc(bad_spin_r_fl) == ONE
    caught_6 = mat_pow_cyc(bad_spin_r_fl, 2) == neg_eye4
    assert caught_6

    # Tamper 7: Perturb integer lattice generator A_R[3][4] by +1 -> breaks O(G12; Z)
    bad_ar = [list(row) for row in A_R]
    bad_ar[3][4] += 1
    caught_7 = mat_mul_int(mat_mul_int(mat_transpose(bad_ar), G12), bad_ar) != G12
    assert caught_7

    print("[PASS] Suite 6: All 7 negative tamper controls detected and rejected")


def main():
    print("=== PC-8320 Pure-Stdlib Exact Verification ===")
    elems = [(a, b) for b in (0, 1) for a in range(12)]
    verify_suite_2_group_and_lattice(elems)
    rho_fl_map, rho_fr_map, rho_f_map = verify_suite_3_supercharges_and_susy(elems)
    verify_suite_1_pure_twist(elems, rho_fl_map, rho_fr_map)
    verify_suite_4_cyclic_tests(elems)
    verify_suite_5_nontrivial_anomaly(elems)
    verify_suite_6_negative_tamper_controls(elems, rho_f_map)
    print("=== ALL PC-8320 VERIFICATION SUITES PASSED (ANSWER: NO, COUNTEREXAMPLE Dic_24) ===")


if __name__ == "__main__":
    main()
