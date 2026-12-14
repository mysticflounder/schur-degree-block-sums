/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Models
public import ClassicalSchur.TriangleRamseyFour62.Split

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 3, part 27 (chunks 58 to 59, 64 models, 211 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c58_g0_ok :
    ∃ ts, checkModelList modelsShard3_c58_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d240c2c7 (.failContra10 2 1 6 0x55444e143)))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 8 1 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 6 0 (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 9 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1551744f38b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g1_ok :
    ∃ ts, checkModelList modelsShard3_c58_g1 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d238c2c9 (.failContra10 2 1 6 0x50f288183)))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g2_ok :
    ∃ ts, checkModelList modelsShard3_c58_g2 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1655440f38b)))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 7 0x1551744f38b)))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g3_ok :
    ∃ ts, checkModelList modelsShard3_c58_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d238c2c9 (.failContra10 2 1 6 0x5543cd206)))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1551744f38b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g4_ok :
    ∃ ts, checkModelList modelsShard3_c58_g4 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 10 1 (.failExc10 2 1 6 0x54f248183 (.failContra10 2 2 6 0x5d6450144)))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g5_ok :
    ∃ ts, checkModelList modelsShard3_c58_g5 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1551744f38b))))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g6_ok :
    ∃ ts, checkModelList modelsShard3_c58_g6 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d238c2c8 (.failContra10 2 1 6 0x5543cd183)))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c58_g7_ok :
    ∃ ts, checkModelList modelsShard3_c58_g7 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x51238c2c8 (.failContra10 2 1 6 0x54f247183))),
    (.triStar 6 1 (.triStar 10 0 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 2 7 0x1651540f38b)))),
    (.triStar 10 1 (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 2 7 0x1651540f38b))))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1655444f38b)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c58` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c58_ok :
    ∃ ts, checkModelList modelsShard3_c58 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c58_g0_ok) certsShard3_c58_g1_ok) certsShard3_c58_g2_ok) certsShard3_c58_g3_ok) certsShard3_c58_g4_ok) certsShard3_c58_g5_ok) certsShard3_c58_g6_ok) certsShard3_c58_g7_ok

private theorem certsShard3_c59_g0_ok :
    ∃ ts, checkModelList modelsShard3_c59_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d238c2c8 (.failContra10 2 1 6 0x5543cd243)))),
    (.triStar 5 2 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 2 7 0x1655444f38b))))),
    (.triStar 6 1 (.failExc10 2 0 6 0x4d238c2c8 (.failContra10 2 1 6 0x50f247143)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g1_ok :
    ∃ ts, checkModelList modelsShard3_c59_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d238c2c8 (.failContra10 2 1 6 0x5543cd247)))),
    (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x51344f246 (.failContra10 2 1 6 0x59538d288)))),
    (.triStar 4 0 (.failExc10 3 0 6 0x48c2ca202 (.failContra10 3 1 6 0x5533cd247)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g2_ok :
    ∃ ts, checkModelList modelsShard3_c59_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 4 0 6 0x5533cd202 (.failContra10 4 1 6 0x50e289143))),
    (.triStar 4 0 (.failExc10 3 0 6 0x48c2ca242 (.failContra10 3 1 6 0x5533cd207))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48c2ca247 (.failContra10 2 1 6 0x5133cd206)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g3_ok :
    ∃ ts, checkModelList modelsShard3_c59_g3 ts = true :=
  ⟨[
    (.triStar 2 1 (.failExc10 3 0 6 0x4d234c2ca (.failContra10 3 1 6 0x54f2481c4))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g4_ok :
    ∃ ts, checkModelList modelsShard3_c59_g4 ts = true :=
  ⟨[
    (.triStar 10 2 (.failExc10 2 0 6 0x4d234c2c7 (.failContra10 2 1 6 0x50f248183))),
    (.triStar 11 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 11 2 (.failExc10 2 0 6 0x4d234c288 (.failContra10 2 1 6 0x50f247183)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g5_ok :
    ∃ ts, checkModelList modelsShard3_c59_g5 ts = true :=
  ⟨[
    (.triStar 10 0 (.triStar 5 2 (.failExc10 2 0 6 0x51344f246 (.failContra10 2 1 6 0x59538d203)))),
    (.triStar 4 0 (.triStar 2 1 (.failExc10 3 0 6 0x4d234c2ca (.failContra10 3 1 6 0x5543ce207)))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g6_ok :
    ∃ ts, checkModelList modelsShard3_c59_g6 ts = true :=
  ⟨[
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 3 0 (.triStar 10 2 (.failExc10 2 0 6 0x4d234c2c7 (.failContra10 2 1 6 0x5543ce206)))),
    (.triStar 8 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247)))
  ], by decide +kernel⟩

private theorem certsShard3_c59_g7_ok :
    ∃ ts, checkModelList modelsShard3_c59_g7 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 2 0 6 0x48c2ca207 (.failContra10 2 1 6 0x5543cd183))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c59` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c59_ok :
    ∃ ts, checkModelList modelsShard3_c59 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c59_g0_ok) certsShard3_c59_g1_ok) certsShard3_c59_g2_ok) certsShard3_c59_g3_ok) certsShard3_c59_g4_ok) certsShard3_c59_g5_ok) certsShard3_c59_g6_ok) certsShard3_c59_g7_ok

end ClassicalSchur.TriangleRamseyFour62
