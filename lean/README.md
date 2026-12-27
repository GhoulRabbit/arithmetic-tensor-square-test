# Lean verification for the square test, version 1.2

The proofs use Lean 4.19.0 and mathlib v4.19.0. They cover two results
from Section 3 of the paper. All mathematical arguments in the source
files are checked by the Lean kernel.

## Exact scope

* In `Change.lean`, `Square157.register_change` chooses two 0–1
  integral end maps P and Q for each integer q at least two. Their
  reductions are mutually inverse in both orders. The same maps work
  for every finite remote register size r and every rational crossing C
  on q times r with odd entry denominators and reduction equal to the
  identity. The theorem produces a rational orbit V indexed by all
  integers. V(0) is the contracted matrix in the paper. The identities
  V(n) transposeH(V(n+1)) = transposeH(V(n+1)) V(n) = I hold at every
  integer. Each V(n) has a reduction given by a six-step cycle tensored
  with the identity on the remote register. The six-step claim concerns
  the reductions. There is no periodicity assumption on V.
* In `Improvement.lean`, `Square157.strict_improvement` proves that the
  difference between the two printed bounds is strictly greater than
  (2 − √2) log 2 for every integer q at least two. The proof compares
  the expressions directly by a polynomial identity and a squared
  Cauchy inequality. In particular it has no assumption on a preflat.

The geometric strip inequalities and limiting arguments, the
derivation of the square-test bounds for preflats, the asymptotic
limit of the improvement, the fusion results and the certificate
theorems remain paper proofs. This is a partial formalization.

## Correspondence of definitions

Rows are outputs. `Register.lean` indexes a wire by (bit, symbol).
P has row (u,j) and column (a,s), Q has row (b,t) and column (z,j).
The gate has row ((b,u),t) and column ((a,z),s). Thus the input
vertical indices occur in order (z,s), in place of (s,z) in the
display. The row masks use the order in the paper. The parity of
the step determines which of the two vertical orders is used for
the row and for the column. The function `ht` exchanges only b and a.
All tests of the two- and three-symbol matrices close by kernel
reduction. `Blocks.lean` proves preservation under disjoint union
and relabeling, then constructs every size by induction in steps of two.

`Orbit.lean` adds the remote identity and checks the full contraction
`woven` with C. An entry x has residue a when some integers d and m
satisfy d mod 2 = 1, m mod 2 = a and d x = m. In `Change.lean` a
single denominator is derived from these individual witnesses.
`Lift.lean` uses the integral adjugate to lift a modular inverse.
`Bilateral.lean` constructs both rays and joins them at the original
rational matrix. Negative steps transpose before inversion.

## Reproduction

Use Python 3.10 or later and a built mathlib checkout at tag v4.19.0.
With the matching Lean executable on PATH, run from that checkout

```sh
lake env python /path/to/lean/verify.py
```

Alternatively, set `LEAN157_LEAN` to the absolute path of the Lean
4.19.0 executable and `LEAN157_MATHLIB` to the built mathlib checkout,
then run `python verify.py` from this directory. The verifier needs
no network access. It compiles the modules in order in a fresh temporary
directory with one worker and warnings treated as errors. Every displayed
dependency check must use only `propext`, `Classical.choice` and
`Quot.sound`. The recorded run is in `verification.txt`.
`SHA256SUMS` covers the exact source files, this guide, the verifier and
that record. Use `sha256sum -c SHA256SUMS` to check the files.

