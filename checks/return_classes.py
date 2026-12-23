"""Paper 08, Sections 6–7. Reproduce both separations with integer arithmetic.

Run with Python 3.10+ and no dependencies. The 52 ordered cuts exhaust the
possibilities for the first word. The last loop tests examples of the general
substitution proved in Section 7. No integer Collatz cycles are assumed.
"""


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def rotations(word):
    for i in range(len(word)):
        yield word[i:] + word[:i]


def gaps(word, letter):
    pos = [i for i, digit in enumerate(word) if digit == letter]
    return [(pos[(i + 1) % len(pos)] - t - 1) % len(word)
            for i, t in enumerate(pos)]


def roots(piece):
    for size in range(1, len(piece) + 1):
        copies, remainder = divmod(len(piece), size)
        if not remainder and piece[:size] * copies == piece:
            yield piece[:size]


def cuts(word):
    for rotation in rotations(word):
        for boundary in range(1, len(word)):
            for x in roots(rotation[:boundary]):
                for y in roots(rotation[boundary:]):
                    yield x, y


def affine(word):
    c = 0
    for j, bit in enumerate(word):
        if bit == "1":
            c = 3 * c + 2**j
    return c, 2**len(word) - 3**word.count("1")


def minor(x, y):
    cx, mx = affine(x)
    cy, my = affine(y)
    return cx * my - cy * mx


def stripped(n):
    n = abs(n)
    for p in (2, 3):
        while n and n % p == 0:
            n //= p
    return n


def check():
    positive, negative = "0011011", "0010111"
    for word in (positive, negative):
        require((len(word), word.count("1")) == (7, 4), word)
        require(3**4 < 2**7 < 4**4 and list(roots(word)) == [word], word)
    require(gaps(positive, "0") == [0, 2, 2], "singleton coding")
    values = [stripped(minor(x, y)) for x, y in cuts(positive)]
    expected = [5, 7, 11, 13, 19, 41, 43, 55, 85, 125, 215]
    require(len(values) == 52 and sorted(set(values)) == expected, values)
    print("0011011, 52 ordered choices, stripped determinants", expected)
    require(set(gaps(negative, "0")) == {0, 1, 3}, "zero gaps")
    require(set(gaps(negative, "1")) == {0, 1, 2}, "one gaps")
    x, y = "101", "1100"
    require(x + y in rotations(negative), "rotation")
    require((affine(x)[1], affine(y)[1], minor(x, y)) == (-1, 7, 54), "minor")
    print("0010111, straddling pair (101)(1100), determinant 54")
    for n in range(2, 22):
        seed = "0" + "011" * n
        image = "".join("01" if b == "0" else "01011" for b in seed)
        s, k = len(image), image.count("1")
        require((s, k) == (12*n + 2, 7*n + 1), n)
        require(3**k < 2**s < 4**k and list(roots(image)) == [image], n)
    print("20 sample images satisfy the length, count and primitivity checks.")


if __name__ == "__main__":
    check()
