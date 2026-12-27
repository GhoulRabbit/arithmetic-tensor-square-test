"""Verify the 3-to-2 change of registers, using only integer operations."""


def mat(rows, n):
    return [[(h >> j) & 1 for j in range(n)] for h in rows]


def multiply(A, B):
    return [[sum(a*b for a, b in zip(row, column)) % 2
             for column in zip(*B)] for row in A]


def equal_identity(A):
    return A == mat([1 << j for j in range(len(A))], len(A))


def gamma(M):
    # Transpose only the horizontal indices.
    return [[M[6*(j//6)+i%6][6*(i//6)+j%6] for j in range(12)]
            for i in range(12)]


P = mat([1, 20, 16, 3, 35, 8], 6)
Q = mat([1, 9, 6, 32, 4, 24], 6)
assert equal_identity(multiply(P, Q))
assert equal_identity(multiply(Q, P))
W = [[sum(P[2*j+u][3*a+s] * Q[3*b+t][2*j+z] for j in range(3)) % 2
      for a in range(2) for s in range(3) for z in range(2)]
     for b in range(2) for u in range(2) for t in range(3)]

# Each row below contains the twelve hexadecimal row masks of a matrix.
certificate = """
001 201 102 110 11a 225 80a 100 605 080 005 04a
601 004 001 0dc 0c8 623 800 202 090 002 502 050
684 680 142 010 15a 021 800 108 480 2a4 280 048
723 084 703 09c 088 003 818 522 080 100 400 058
2a5 005 002 910 01a 285 81a 11a 204 604 404 040
002 884 400 01c 008 421 81c 600 09c 603 303 040
"""
orbit = [mat([int(h, 16) for h in line.split()], 12)
         for line in certificate.strip().splitlines()]
assert len(orbit) == 6
assert W == orbit[0]
for A, B in zip(orbit, orbit[1:]+orbit[:1]):
    assert equal_identity(multiply(A, gamma(B)))
    assert equal_identity(multiply(gamma(B), A))
print("PASS, arithmetic over F2, W = W0 and Wi gamma(Wi+1) = I cyclically")
