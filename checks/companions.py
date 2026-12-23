"""Exact replay of Paper 09's finite affine table. Python 3, no dependencies."""
from fractions import Fraction as Q


def run(word, x):
    for e in word:
        x = (3*x + 1) / (2**int(e))
    return x


def check():
    maps = {
        "H": (1, -2), "A": (2, -3), "G": (4, -3), "Z": (Q(1,2), -Q(1,2)),
        "M1": (16, -3), "M2": (4, -1), "N1": (8, -3), "N2": (2, -1),
    }
    table = {
        "H": "12/21/H 122/211/A 3/1/G",
        "A": "12/13/H 122/131/A",
        "G": "1/2/A 2/2/G 3/2/N1",
        "M1": "1/3/G 2/3/N1 3/3/M1",
        "M2": "1/1/G 2/1/N1 3/1/M1",
        "N1": "1/5/Z 2/4/N2 3/4/M2",
        "N2": "1/3/Z 2/2/N2 3/2/M2",
        "Z": "1/1/Z 12451/41212/M2 12542/41112/M1",
    }
    count = 0
    for source, row in table.items():
        a, b = maps[source]
        for edge in row.split():
            u, v, target = edge.split("/")
            c, d = maps[target]
            # Equality at zero and one determines each affine map over Q.
            for x in (Q(0), Q(1)):
                if run(v, a*x+b) != c*run(u, x)+d:
                    raise ValueError((source, edge, x))
            count += 1
    # Clear the common 2^h from F_{11(h+2)}(2z+1) = F_{12h}(z).
    for z in (Q(0), Q(1)):
        if (3*run("11", 2*z+1)+1)/4 != 3*run("12", z)+1:
            raise ValueError("Replacement identity")
    print(f"Paper 09 verified {count} affine edges and the entrance replacement.")


if __name__ == "__main__":
    check()
