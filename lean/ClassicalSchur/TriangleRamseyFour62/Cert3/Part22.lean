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
# Mode-1 refutation certificates, shard 3, part 22 (chunks 48 to 49, 64 models, 244 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c48_g0_ok :
    ∃ ts, checkModelList modelsShard3_c48_g0 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 9 1 (.triStar 4 0 (.triStar 5 1 (.triStar 8 0 (.triStar 10 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 5 0x1348c2c3 (.failContra10 2 1 5 0x1550e346)))))))))),
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 7 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x55434c285)))),
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 1 6 0x59538c203 (.failContra10 2 2 6 0x61740f144))))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g1_ok :
    ∃ ts, checkModelList modelsShard3_c48_g1 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289)))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g2_ok :
    ∃ ts, checkModelList modelsShard3_c48_g2 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 8 2 (.failExc10 2 0 7 0x1349534c2c9 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 5 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 8 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 8 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g3_ok :
    ∃ ts, checkModelList modelsShard3_c48_g3 ts = true :=
  ⟨[
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x54c2881c3))),
    (.triStar 8 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 7 1 (.triStar 3 1 (.triStar 10 0 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 2 7 0x1755644e304)))))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g4_ok :
    ∃ ts, checkModelList modelsShard3_c48_g4 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x54c2881c5))),
    (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x4d244b286 (.failContra10 2 2 6 0x61740f144)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55438d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g5_ok :
    ∃ ts, checkModelList modelsShard3_c48_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55438d207))),
    (.triStar 10 1 (.failExc10 2 1 6 0x54d288183 (.failContra10 2 2 6 0x617450144))),
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d207))))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g6_ok :
    ∃ ts, checkModelList modelsShard3_c48_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 3 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x55434c288)))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x55434c205))))
  ], by decide +kernel⟩

private theorem certsShard3_c48_g7_ok :
    ∃ ts, checkModelList modelsShard3_c48_g7 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 7 2 (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 10 1 (.failExc10 2 1 6 0x54c288183 (.failContra10 2 2 6 0x617450144)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c48` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c48_ok :
    ∃ ts, checkModelList modelsShard3_c48 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c48_g0_ok) certsShard3_c48_g1_ok) certsShard3_c48_g2_ok) certsShard3_c48_g3_ok) certsShard3_c48_g4_ok) certsShard3_c48_g5_ok) certsShard3_c48_g6_ok) certsShard3_c48_g7_ok

private theorem certsShard3_c49_g0_ok :
    ∃ ts, checkModelList modelsShard3_c49_g0 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 2 2 (.triStar 6 1 (.failExc10 3 1 6 0x59538c247 (.failContra10 3 2 6 0x61440f144)))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d206))))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g1_ok :
    ∃ ts, checkModelList modelsShard3_c49_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 9 0 (.failExc10 2 1 6 0x59538c1c3 (.failContra10 2 2 6 0x61740f144)))),
    (.triStar 4 0 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 4 0 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 6 1 (.failExc10 2 0 6 0x4d23cb245 (.failContra10 2 1 6 0x50d288183)))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g2_ok :
    ∃ ts, checkModelList modelsShard3_c49_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 8 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cb245 (.failContra10 2 1 6 0x55434c286)))),
    (.triStar 9 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d244b285 (.failContra10 2 1 6 0x55438c1c3)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x51334b103 (.failContra10 2 1 6 0x54e207185)))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g3_ok :
    ∃ ts, checkModelList modelsShard3_c49_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x4d23cb245 (.failContra10 2 1 6 0x50c288184))),
    (.triStar 6 1 (.triStar 8 1 (.failExc10 2 0 6 0x4d244b285 (.failContra10 2 2 6 0x61740f103)))),
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x51240b287 (.failContra10 2 1 6 0x59544d143)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289)))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g4_ok :
    ∃ ts, checkModelList modelsShard3_c49_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 10 1 (.triStar 5 2 (.failExc10 2 0 7 0x1349534c2c9 (.failContra10 2 1 6 0x58e287183)))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 6 2 (.triStar 8 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d207))))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g5_ok :
    ∃ ts, checkModelList modelsShard3_c49_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 10 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x59538c1c3)))),
    (.triStar 6 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x59538c285))))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g6_ok :
    ∃ ts, checkModelList modelsShard3_c49_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 8 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 8 1 (.triStar 10 2 (.failExc10 2 1 6 0x59538c183 (.failContra10 2 2 6 0x617450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c49_g7_ok :
    ∃ ts, checkModelList modelsShard3_c49_g7 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 7 0 (.failExc10 2 1 6 0x54e286143 (.failContra10 2 2 6 0x5d644c204))),
    (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d1c6))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c49` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c49_ok :
    ∃ ts, checkModelList modelsShard3_c49 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c49_g0_ok) certsShard3_c49_g1_ok) certsShard3_c49_g2_ok) certsShard3_c49_g3_ok) certsShard3_c49_g4_ok) certsShard3_c49_g5_ok) certsShard3_c49_g6_ok) certsShard3_c49_g7_ok

end ClassicalSchur.TriangleRamseyFour62
