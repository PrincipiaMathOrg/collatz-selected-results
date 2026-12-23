"""Exact checks for the finite identities in paper 10. No Lean build."""

from fractions import Fraction as F


def advance(s, c, count):
    """Affine coefficient and constant, with integral parity at h >= 64."""
    for _ in range(count):
        assert (s * 2**64) % 2 == 0
        if c % 2:
            s, c = 3 * s, 3 * c + 1
        s, c = F(s, 2), c // 2
    return s, c


def check_signed():
    rows = [
        (8192, 325, 21, 8, 40, 20, 1),
        (786432, 2741, 32, 14, 51, 26, 1),
        (196608, 1541, 28, 12, 47, 24, 1),
        (786432, 2741, 32, 14, 51, 26, 1),
        (196608, 1541, 28, 12, 47, 24, 1),
        (1024, 142, 15, 5, 34, 17, 3),
    ]
    for phase, (k, f, i, j, ip, jp, w) in enumerate(rows):
        assert (k * 2**phase - f) % 9 == 1
        assert advance(k, -f, i) == advance(1, -1, j)
        assert advance(9 * k, -9 * f - 1, ip) == advance(F(1, 128), -1, jp)
        old_k, old_f, *_, old_w = rows[(phase - 7) % 6]
        gain = 128 * w * k - old_w * old_k
        assert gain >= 0 and gain * 2**64 > w * f - old_w * old_f
    assert advance(1, -12, 5) == advance(F(1, 16), -1, 1)
    assert advance(9, -109, 9) == (F(3**6, 2**9), -17)
    assert advance(1, -17, 11) == (F(3**7, 2**11), -17)
    for h in range(57, 64):
        x = 2**h - 1
        for _ in range(h + 490):
            x = (3 * x + 1) // 2 if x % 2 else x // 2
        assert x == 1
    z = F(29, 32)
    assert F(91, 128) * z + F(157, 128) / z < 2
    assert 9152 * (1 - z) ** 2 >= 35 * (1 + z**2)
    assert z * 35 + 9152 * (1 - z) <= 890
    print("Paper 10: six relay phases, seven terminal starts and drift constants passed")


if __name__ == "__main__":
    check_signed()
