# Lean 4 formalization: the exponent skeleton and the elementary lemmas

This directory is a Lake project (`MmxLean`, Lean `v4.37.0-rc2`, Mathlib pinned to commit
`065b579eb34c2ff551de6ae0177932a0667ef550` in `lakefile.toml` and `lake-manifest.json`). It formalizes the parts of two
manuscripts that can be stated and proved with Mathlib as it is:

- the application paper, *The Memory–Magic Tradeoff in One-Pass Clifford+T Compilation* (IEEE TIT version of
  arXiv:2609.37368; labels such as `thm:rate10641`, `lem:gibbs`);
- Part II of the companion manuscript, *Clifford+T words near rotation cosets below the square-root barrier* (in
  preparation; labels such as `lem:aux`, `prop:packet`, `thm:frequency`). Part II proves the tube bounds behind the
  rate 106/41.

Each theorem carries a docstring `paper: <label>` naming the statement it formalizes.

## What is proved

124 theorems in 3,299 lines. No file contains `sorry`, `admit`, `native_decide` or a new axiom. Every theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`; the `#print axioms` output is in `checks/`.

| Module | Theorems | Content |
|---|---|---|
| `A` | 35 | Monomial counts of the auxiliary-polynomial bases and their exponent sums; the determinant exponent identity of the auxiliary polynomial (`lem:aux`) and its general-scale form (`eq:long-upper`); the large-section exponent; the valuation counts of the rich-surface lemma (`lem:rich`): the two-variable degree sums, linear blocks, and the partition of degree indices |
| `B` | 22 | The case analysis of the packet bound (`prop:packet`), all eight entries of the hyperplane-part tables (`prop:sections`), the profile 11/16 − 3c/4 and its fixed point (`thm:profile`), the critical-scale exponent 127/335 and the threshold 28/335 (`thm:critical`), and the discard exponents of the long-packet nesting (`prop:long`) |
| `C` | 7 | The two comparison lemmas (`lem:comparison`, `lem:comparison-typed`), the profile (41 − 48c)/58 with fixed point 41/106 and its admissibility conditions (`thm:frequency`), the per-packet profile (31 − 36c)/44, the rate arithmetic of `thm:rate10641`, and the phase-frequency measure lemma (`lem:frequency`, constant 256) |
| `D` | 10 | Algebraic core of the determinant method: a nonzero element of ℤ[√2] has norm of modulus at least one; the column bound for determinants; kernel vectors from signed minors; divisibility of evaluation determinants by powers of an ideal for one and two variables and for linear blocks |
| `H` | 15 | Heights over ℤ[√2]: balancing by units (H1), the lower bound h(v) ≥ 1 (H2), the lattice count in a two-place box (H3), the K-structure of the packet lattice, a packing bound for successive minima, and Minkowski's theorem for projected sections |
| `G` | 12 | Tube geometry: the local coordinates of a packet, the cosine-arc lemma, boundedness of the phase rotations, from a measure bound to a count of packets, the Hölder step, and the limit and unit conversions of the assembly |
| `I` | 23 | Information theory of the rate reduction: the Gibbs variational inequality, the cost-weighted mutual-information lemma (`lem:gibbs`), Fano's inequality, the assembly of the rate theorem, and the profile sum |

Some statements were first specified imprecisely, for example without a sign condition or with too small a constant.
For these the project proves the failing instance as a theorem named `…_counterexample`, followed by the corrected
statement. There are seven such pairs. In each case the corrected statement is the form used in the manuscripts.

## What is not formalized

The following steps are used as hypotheses with explicit exponents, because Mathlib does not contain them:

- Klein's theorem that every surface on a smooth quadric threefold is a complete intersection;
- the Lang–Weil estimate and the effective Noether irreducibility theorem for reductions modulo primes;
- the Bombieri–Pila, Heath-Brown and Salberger determinant counts for curves and surfaces at both real places of ℚ(√2);
- the divisor bound for points on circles in a CM extension (Lemma E5 of the companion);
- Mertens' theorem for ℚ(√2).

The lemmas of Part I of the companion (boxes, sphere sections, rational projections) are likewise not formalized. So
the project checks that the exponents of Theorems D and E, and of the rate 106/41, follow from these inputs, and it
proves every elementary step in between. It does not replace the human check of these inputs.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get   # downloads the prebuilt Mathlib for the pinned commit
lake build
```

To reproduce the axiom check, run `lake env lean` on a file that contains `import MmxLean` followed by
`#print axioms <name>`.

## Provenance

The Lean code was written by GPT-6.2-Astra (OpenAI), effort max, in seven runs on 2026-12-03. The statement
specifications were written by Claude (Anthropic) from the manuscripts. Claude checked that every run builds, contains
no `sorry` or new axiom, and states each theorem as specified. The authors have not yet reviewed the code.
