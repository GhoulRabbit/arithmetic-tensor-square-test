# Geometric bounds and fusion for the square test in arithmetic tensor geometry

Zirun Nie · Version 2.0 · 2 January 2027

[Paper](paper.pdf) · [Standalone TeX source](paper.tex) · [Finite checks](results.txt) · [Version 2.0 build record](build.txt)

The reference problem is [Tokuhiro Eto, Problem 7.13, pp. 45–46](https://hexagonmath.org/pdf/2612.04265v4#page=45). Does every integral four-leg tensor whose reduction modulo two consists of two opposite identity wires have value $4\log q$ at the square for every flat? The results of Sections 2–11 apply to all translation-invariant rational preflats. The unrestricted question remains open for alphabets of size at least three.

**Version 2.0.** Theorem 12.1 shows that if a lift modulo a prime ideal has deficit δ per log letter, then for every sufficiently large n a lift on 2ⁿ letters can retain any fixed deficit below δ/8 at quadratic precision and quadratic log height. This holds for ordinary homogeneous plane prices over number fields and all rational flats in the sense of Eto. Whether a positive deficit occurs remains open.

[Section 12](paper.pdf#page=47) · [Earlier bound](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/6098b8eb2aabc5e04f622d4a313a330386637995/research/v88/deep.md) · [Lean verification](lean/README.md) · [Axiom queries](lean/audit-2.0.txt)

## Results

- Theorems 1.1 and 3.1 give a uniform geometric bound for every alphabet and an estimate for arbitrary displacements. For three symbols the coefficient of $\log 3$ increases from 2.90912466 in [Nilsson’s oblique bound](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/6098b8eb2aabc5e04f622d4a313a330386637995/research/v88/oblique.md) to 3.45701708.
- Theorems 1.2 and 8.1 and Corollary 1.3 give equality for involutive and Hecke braid families in all dimensions, including grouped grids with the stated spectral conditions. Theorem 9.1 is a local matrix identity criterion with rational spectral orbits.
- Theorems 4.3 and 4.4 describe finite composition-factor certificates and propagate their estimates through vertical quotients. Proposition 5.1 gives the numerical rigidity used for the equality results.
- For $I+2P$ with $P$ the ordinary flip, Theorem 10.1 determines exactly how many half-integral spectral residues are needed under products, sums, horizontal subquotients, iterated horizontal duals and arbitrary horizontal lines. The threshold is $d-1$. Under the enlarged operations of Corollary 10.2 the minimum is $\lfloor d/2\rfloor$.
- Theorem 11.2 and Corollary 11.3 give a second-prime obstruction for restricted certificates. The positive lower bounds on certificate costs are compatible with full preflat values.

Version 1.1 revised the introduction, references and acknowledgment.

## Verification

Lean verifies the two-sided rational register orbit for every alphabet of size q ≥ 2, every finite remote register and every rational crossing with odd denominators reducing to the identity modulo two. It also verifies that the two explicit bounds differ by more than (2 − √2) log 2 for every q ≥ 2. The geometric derivation of the bounds, the fusion results and the certificate theorems are proved in the paper. In Section 12 Lean checks the trace and two-by-two matrix inequalities, moment arithmetic and final constants. The construction of a simultaneous price, the grid estimates, differentiation and the integrals remain paper proofs.

[Lean sources and build instructions](lean/README.md) · [Verification record](lean/verification-4.37.1.json) · [Lean 4.19.0 Source checksums](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/blob/08dc66aadec5d273dcab9a9cf437753081952ed2/lean/checked-sources.sha256)

## Reproduction

The single file `paper.tex` contains the bibliography, table and all proofs. Compile three times with XeLaTeX. The build uses Times New Roman and TeX Gyre Termes Math. Run the following from the directory containing this file.

```sh
xelatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
xelatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
xelatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
python run.py
```

For the checks use Python 3.12 and NumPy 2.3.5, with assertions enabled. No data downloads are required. The SHA-256 values in `SHA256SUMS` apply to the distributed files. Recompiling can change PDF metadata and font subset names.

| File  | Scope |
|---|---|
| `check-source.py` | Cross-check the printed binary masks against the script, theorem labels and bibliography keys. |
| `check-bidirectional.py` | Verify all six cyclic matrix identities over the field with two elements. |
| `check.py` | Test rectangular dimensions, traces on continued arms, and one boundary change of basis on a grid, using exact arithmetic. |
| `check-hecke.py` | Test the ordered Hecke models, weighted trace identities and finite differences over a prime field. |
| `check-rll.py` | Test additive and multiplicative local matrix identities over a prime field and tabulate numerical coefficients. |
| `check-dual.py` | Test inverse partial transposes, quantum minors, exterior columns, path degrees and the enlarged residue rule. |
| `check-delay.py` | Test strip flattening ranks for products containing modular swaps. |

The displayed six-cycle calculation is a complete finite step in the proof. The remaining numerical examples are consistency checks. General geometric, representation-theoretic and limiting arguments are proved in the text.

## Problem and version links

[Tokuhiro Eto, Problem 7.13, pp. 45–46](https://hexagonmath.org/pdf/2612.04265v4#page=45) · [Paper page](https://ghoulrabbit.github.io/arithmetic-tensor-square-test/) · [Version 2.0](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/tree/v2.0) · [Version 1.2](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/tree/v1.2) · [Version 1.0](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/tree/v1.0) · [Version 1.1](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/tree/v1.1) · [Citation](CITATION.cff) · [Original checksums](https://github.com/GhoulRabbit/arithmetic-tensor-square-test/blob/08dc66aadec5d273dcab9a9cf437753081952ed2/SHA256SUMS)

Must every lift of the two opposite identity wires modulo two attain the full square value for every flat? Theorems 1.1 and 3.1 strengthen the lower bound for every alphabet. The paper proves equality for the specified involutive and Hecke braid lifts, including spectral grids, and for horizontal flags with successive quotients of dimension at most two. It also gives sharp spectral thresholds for a family of finite certificates. The unrestricted ternary case remains open.

模二为两对对边恒等连线的整数张量，在方形上的值是否总为 4 log q？我们提高了所有字母数的统一下界。三元时系数从约 2.90912466 提高到约 3.45701708。对文中两类辫算子产生的提升及各商维数至多为二的水平不变旗，证明满值。任意三元提升仍待解决。定理 12.1 证明，若某个素理想下存在按字母数的对数归一化的损失 δ，则对所有充分大的 n，都能在每边 2ⁿ 个字母、同余精度与对数高度均为二次量级的条件下，保住任意小于 δ/8 的损失。一般情形是否存在正损失仍然开放。

Zirun Nie. Geometric bounds and fusion for the square test in arithmetic tensor geometry. Preprint, version 2.0, 2 January 2027. https://github.com/GhoulRabbit/arithmetic-tensor-square-test/tree/v2.0
