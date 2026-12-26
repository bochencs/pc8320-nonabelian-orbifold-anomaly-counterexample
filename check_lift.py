"""Exact finite checks for the revised lift. Run python3 -I -B check_lift.py."""
from fractions import Fraction
from itertools import product

GROUP = list(product(range(12), range(2)))
Q8 = [g for g in GROUP if g[0] % 3 == 0]
IDENTITY = (0, 0)
ONE = (1,) * 8
ZERO = (0,) * 8
H = (ZERO, 1, 0)
# Source-to-target permutations on the concatenated coordinates.
TABLE = {
    "r": ((1, 0, 3, 2, 4, 7, 5, 6), (1, 3), ()),
    "s": ((2, 3, 0, 1, 4, 5, 7, 6), (1, 2, 4, 5, 6, 7), (4,)),
}


def mul(g, h):
    a, b = g
    c, d = h
    return ((a + (-1)**b * c + 6 * b * d) % 12, b ^ d)


def order(g):
    power = IDENTITY
    for k in range(1, 25):
        power = mul(g, power)
        if power == IDENTITY:
            return k
    raise AssertionError(g)


def bilinear(m, n):
    return sum(m[i] * sum(n[:i]) for i in range(8))


def lattice_product(p, q):
    m, v, a = p
    n, w, b = q
    pairing = sum(n[4:]) - sum(n[:4])
    assert pairing % 2 == 0
    k = tuple(x + y for x, y in zip(m, n))
    phase = a + b + bilinear(m, n) + v * (pairing // 2)
    if v and w:
        phase += bilinear(k, ONE)
        k = tuple(x + 1 for x in k)
    return k, v ^ w, phase % 2


def transform(p, word):
    m, v, sign = p
    for letter in reversed(word):
        perm, conjugated, negative = TABLE[letter]
        sign += sum(m[i] for i in negative)
        sign += sum(m[i] * m[j] for i in range(8) for j in range(i + 1, 8)
                    if perm[i] > perm[j])
        z, b = [0] * 8, [0] * 8
        for i, k in enumerate(perm):
            z[k] = -m[i] if i in conjugated else m[i]
            b[k] = -v if i in conjugated else 0
        sign += bilinear(z, b)
        m = tuple(x + y for x, y in zip(z, b))
    return m, v, sign % 2


def check_lattice():
    simple = [tuple(int(i == j) - int(i == j + 1) for i in range(8)) for j in range(7)]
    simple.append((0,) * 6 + (1, 1))
    generators = [(m, 0, 0) for m in simple] + [H]
    for p in generators:
        assert transform(p, "r" * 12) == p
        assert transform(p, "ss") == transform(p, "r" * 6)
        assert transform(p, "sr") == transform(p, "r" * 11 + "s")
        for q in generators:
            for letter in TABLE:
                assert transform(lattice_product(p, q), letter) == lattice_product(
                    transform(p, letter), transform(q, letter))
            for t in generators:
                assert lattice_product(lattice_product(p, q), t) == lattice_product(
                    p, lattice_product(q, t))
    assert transform(H, "ss") == ((-1,) * 4 + (0,) * 4, 1, 1)
    assert transform(H, "sr") == ((0,) * 2 + (-1,) * 6, 1, 0)
    for m, w, n, z in product(range(2), repeat=4):
        assert (m * z + (m + n) * (w + z) - m * w - n * z - w * n) % 2 == 0
    print("A1 cocycle, D8 generators and H: OK")


def clifford(state, word, offset):
    # The Fock state is (subset of occupied modes, real sign).
    mask, sign = state
    for letter in reversed(word):
        perm, conjugated, negative = TABLE[letter]
        flip = [i - offset for i in conjugated if offset <= i < offset + 4]
        sign *= (-1)**(len(flip) // 2)  # i^{|J|}
        for i in reversed(flip):
            parity = bin(mask & ((1 << i) - 1)).count("1") + ((mask >> i) & 1)
            sign *= (-1)**parity
            mask ^= 1 << i
        occupied = [j + offset for j in range(4) if (mask >> j) & 1]
        sign *= (-1)**sum(i in negative for i in occupied)
        sign *= (-1)**sum(perm[i] > perm[j] for i in occupied for j in occupied if i < j)
        mask = sum(1 << (perm[i] - offset) for i in occupied)
    return mask, sign


def traces(g, offset):
    # Physical D4 point action and the Spin(8) vector action of the enhanced symmetry.
    x, y, point = 0, 0, 0
    for start in range(offset, offset + 4):
        i, t, delta = start, 1, 1
        for letter in "s" * g[1] + "r" * g[0]:
            perm, conjugated, negative = TABLE[letter]
            t *= (-1 if i in negative else 1)
            delta *= (-1 if i in conjugated else 1)
            i = perm[i]
        if i == start:
            x += t
            y += delta * t
            point += delta
    return x + y, point + 1 + (-1 if offset and g[1] else 1)


def check_currents():
    for offset, mask in product((0, 4), range(16)):
        state = (mask, 1)
        assert clifford(state, "r" * 12, offset) == state
        assert clifford(state, "ss", offset) == clifford(state, "r" * 6, offset)
        assert clifford(state, "sr", offset) == clifford(state, "r" * 11 + "s", offset)
    contributions = []
    for offset in (0, 4):
        for index, rank in enumerate((8, 6)):
            reduced = sum(Fraction(traces(g, offset)[index] - rank, 4 if g == (6, 0) else 2)
                          for g in Q8 if g != IDENTITY)
            contributions.append(reduced / 16)
    assert contributions == [Fraction(-13, 8), Fraction(-7, 8), -1, -1]
    total = sum(contributions[:2]) - sum(contributions[2:])
    assert total == Fraction(-1, 2)
    print("Spin(8) relations on both 16-state Fock spaces: OK")
    print("Q8 reduced contributions", " ".join(map(str, contributions)), "total", total)


def phase(g, h, k):
    return (g[0] % 2) * h[1] * k[1]


def check_level_and_class():
    # Check the angle table against the traces of every power.
    # Each row gives real traces at power one, squared angle norms and period.
    types = {
        (8, 6): (0, 0, 1),
        (0, 2): (Fraction(3, 8), Fraction(1, 8), 4),
        (0, -2): (Fraction(1, 2), Fraction(1, 2), 2),
        (2, 3): (Fraction(2, 9), Fraction(4, 9), 3),
    }
    cycles = {
        1: [(8, 6)],
        2: [(8, 6), (0, -2)],
        3: [(8, 6), (2, 3), (2, 3)],
        4: [(8, 6), (0, 2), (0, -2), (0, 2)],
    }
    for g in GROUP:
        n = order(g)
        for offset in (0, 4):
            pair = traces(g, offset)
            d4, physical, period = types[pair]
            assert n % period == 0 and (n * (d4 + physical)) % 2 == 0
            power = IDENTITY
            for i in range(n):
                assert traces(power, offset) == cycles[period][i % period]
                power = mul(g, power)
        if g[0] % 2 and g[1]:
            assert n == 4
    assert sum(mul(g, h) == mul(h, g) for g, h in product(GROUP, repeat=2)) == 216
    a, b, c = (3, 0), (6, 1), (9, 1)
    terms = ((a, b, c), (b, c, a), (c, a, b))
    assert all(mul(i, j) == k for i, j, k in terms)
    assert sum(phase(i, j, k) for i, j, k in terms) % 2 == 1
    for g, h, k, l in product(GROUP, repeat=4):
        delta = (phase(h, k, l) - phase(mul(g, h), k, l)
                 + phase(g, mul(h, k), l) - phase(g, h, mul(k, l)) + phase(g, h, k))
        assert delta % 2 == 0
    print("24 cyclic checks, 216 commuting pairs, bar pairing and 3-cocycle: OK")


if __name__ == "__main__":
    check_lattice()
    check_currents()
    check_level_and_class()
