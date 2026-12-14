# The Schur degree of block sums: L(4) = 16 and L(5) ≥ 49

This repository contains a paper by Adam McKenna (2026), its Lean 4
formalization, and the programs for its computer checks.

- Paper: [paper/schur-degree-block-sums.pdf](paper/schur-degree-block-sums.pdf)
  (source: [paper/schur-degree-block-sums.md](paper/schur-degree-block-sums.md))
- Lean library and comparator check: [lean/](lean/)
- Programs for the computer checks: [checks/](checks/)

## Results

S. Eliahou and M. P. Revuelta, *The Schur degree of additive sets*,
Discrete Math. 344(5) (2021) 112332
([doi:10.1016/j.disc.2021.112332](https://doi.org/10.1016/j.disc.2021.112332);
preprint [arXiv:2006.01502](https://arxiv.org/abs/2006.01502)), define a
number L(n) through the Schur degree of the set of block sums of a sequence
of positive integers. They prove S(n−1) + 1 ≤ L(n) ≤ R_{n−1}(3) − 1 and
S(n) ≤ n·L(n), and they conjecture L(n) = S(n−1) + 1 (their Conjecture 5.6).
The conjecture would give S(n) ≤ n(S(n−1) + 1) for the Schur numbers
(Conjecture 5.7) and S(6) ≤ 966 (Conjecture 5.8).

The paper proves:

- **L(4) = 16.** The sequence W = (1,1,1,6,1,1,1,7,1,1,1,6,1,1,1) has
  length 15 and sum 31, each prefix has average at most 4, and its 25 block
  sums are covered by three sumfree sets.
- **L(5) ≥ 49.** A lift turns a partition of the nonzero elements of
  ℤ_{m₁} × ℤ_{m₂} into n − 1 sets that are sumfree in the group into the
  bound L(n) ≥ m₁m₂. A partition of ℤ₇ × ℤ₇ gives L(5) ≥ 49. With the upper
  bound of Eliahou and Revuelta, 49 ≤ L(5) ≤ 61.

So Conjecture 5.6, which states L(4) = 14 and L(5) = 45, is false for
n = 4 and n = 5. Conjectures 5.7 and 5.8 remain open.

## Lean formalization

The library `ClassicalSchur` (Lean 4, Mathlib) proves:

| Lean theorem | Statement |
|---|---|
| `ClassicalSchur.erL_four` | L(4) = 16 |
| `ClassicalSchur.erL_five_bounds` (lower projection) | 49 ≤ L(5) |
| `ClassicalSchur.triangleRamsey_four_62` | R₄(3) ≤ 62 |
| `ClassicalSchur.erL_five_le_61` | L(5) ≤ 61 |
| [`ClassicalSchur.erL_five_bounds_61`](lean/ClassicalSchur.lean) | 49 ≤ L(5) ≤ 61 |
| `ClassicalSchur.lift_lemma` | the lift (Lemma 4.1 of the paper) |
| `ClassicalSchur.le_erL_of_groupPartition` | L(n) ≥ m₁m₂ from a group partition (Corollary 4.2) |
| `ClassicalSchur.le_sdeg_blockSums` | Theorem 4.1 of Eliahou–Revuelta, with a pigeonhole bound for R_k(3) |
| `ClassicalSchur.erL_le` | the upper bound of their Proposition 5.3, with the same bound |

The December revision proves both bounds of Theorem 1.2 in Lean. The
[Ramsey proof](lean/ClassicalSchur/TriangleRamseyFour62.lean) follows
Fettes, Kramer and Radziszowski (2004). Lean derives an exhaustive list
of 4,148 models and checks every refutation tree in the kernel. No external
SAT or LRAT files are required. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

To check the finite computation, start with [the model enumeration](lean/ClassicalSchur/TriangleRamseyFour62/OrbitTables.lean)
and [the verifier](lean/ClassicalSchur/TriangleRamseyFour62/Checker.lean).
The generator named in the file headers produced the tables and trees in
the research project. The repository includes its complete Lean output.
The build checks that the listed models exhaust the enumeration and that
each tree refutes the corresponding model. It does not run the generator.

The September theorem `ClassicalSchur.erL_five_bounds` still gives the
pigeonhole upper bound of 65. The [comparator statement](lean/comparator/ClassicalSolution.lean)
combines its lower bound with `erL_five_le_61` to give 49 ≤ L(5) ≤ 61.

Build (Lean v4.35.0-rc3, Mathlib as pinned in `lean/lake-manifest.json`):

```bash
cd lean
lake exe cache get
lake build
```

The six headline statements are configured for `lake comparator`, the comparator
that the Lean toolchain bundles, against a statement file that imports only
Mathlib; see [lean/comparator/README.md](lean/comparator/README.md). The
workflow [.github/workflows/comparator.yml](.github/workflows/comparator.yml)
is configured to run this check on each push that changes `lean/`, `scripts/` or the
workflow, on each pull request, and when it is started by hand.

## Computer checks

See [checks/README.md](checks/README.md). The programs use only the Python
standard library. The SAT checks use CaDiCaL and drat-trim.

## Provenance

The sequence W, the lift, the original proofs, the programs and the September Lean
formalization were produced with the AI system Claude (Anthropic; model
Claude Opus 5.5) under the direction of Adam McKenna, on 25 and 26
September 2026. Independent Claude agents audited the proofs and the
computations with their own code. Gemini and Claude assisted with the December
Ramsey formalization. Codex assisted with the paper revision and the port to
Lean modules. See "Acknowledgements and use of AI
tools" in the paper.

## How to cite

A. McKenna, *The Schur degree of block sums: L(4) = 16 and L(5) ≥ 49*,
2026. Zenodo, doi:[10.5281/zenodo.22987189](https://doi.org/10.5281/zenodo.22987189).

This DOI covers all versions. Version DOIs: 1.0.1,
[10.5281/zenodo.22987688](https://doi.org/10.5281/zenodo.22987688) (September 2026, before the new Ramsey proof) and 1.0.0,
[10.5281/zenodo.22987190](https://doi.org/10.5281/zenodo.22987190).
See also [CITATION.cff](CITATION.cff).

## License

Apache License 2.0; see [LICENSE](LICENSE).
