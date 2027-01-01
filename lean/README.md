# Lean verification for the square test, version 2.0

The Lean development covers two results from Section 3 and parts of the proof in Section 12.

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

* In [ChordLoss.lean](ChordLoss.lean), the eight declarations in Square157.ChordLoss check the reduction from the two speeds to the trace, the diagonal ordering, determinant and dual trace estimates for the two-by-two matrix, the arithmetic of the five moments and the concluding comparison. The moment values are substituted as rational numbers. The analytic argument for those moments, the valuation estimates, the grid and the passage to metric speeds in Section 12 remain in the text.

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

## Lean 4.37.1

8 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 11 prior axiom reports agree with the preceding release. The [19 named checks](audit-2.0.txt) use only the three standard axioms of Lean.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/tree/08dc66aadec5d273dcab9a9cf437753081952ed2).
