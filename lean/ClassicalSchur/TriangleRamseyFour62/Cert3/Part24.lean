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
# Mode-1 refutation certificates, shard 3, part 24 (chunks 52 to 53, 64 models, 237 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c52_g0_ok :
    ∃ ts, checkModelList modelsShard3_c52_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d238b287 (.failContra10 2 1 6 0x5543cd203)))),
    (.triStar 9 1 (.triStar 5 1 (.triStar 9 0 (.failExc10 2 0 6 0x51334c103 (.failContra10 2 2 7 0x1755640f38a))))),
    (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d238b287 (.failContra10 2 1 6 0x5943cc206)))),
    (.triStar 3 2 (.triStar 9 1 (.failExc10 2 1 6 0x59538c247 (.failContra10 2 2 6 0x61740d286))))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g1_ok :
    ∃ ts, checkModelList modelsShard3_c52_g1 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 6 0x51344f205 (.failContra10 2 1 6 0x5d538c247)))),
    (.triStar 2 1 (.triStar 4 0 (.failExc10 3 0 6 0x4d230b289 (.failContra10 3 1 6 0x5943cd207)))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207))),
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x4d230b287 (.failContra10 2 1 6 0x5543cd206))))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g2_ok :
    ∃ ts, checkModelList modelsShard3_c52_g2 ts = true :=
  ⟨[
    (.triStar 7 0 (.failExc10 3 1 6 0x4d238b204 (.failContra10 3 2 6 0x61540c285))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55334c207))),
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207))),
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g3_ok :
    ∃ ts, checkModelList modelsShard3_c52_g3 ts = true :=
  ⟨[
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51338c207))),
    (.triStar 4 0 (.triStar 10 2 (.triStar 4 1 (.failExc10 3 0 7 0x174d244c2c8 (.failContra10 3 1 6 0x59438d242))))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g4_ok :
    ∃ ts, checkModelList modelsShard3_c52_g4 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 9 2 (.failExc10 2 0 6 0x4d234b286 (.failContra10 2 1 6 0x5543cc207)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x51344f206 (.failContra10 2 2 6 0x610287144))),
    (.triStar 8 1 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x617450289))),
    (.triStar 8 1 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x617450289)))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g5_ok :
    ∃ ts, checkModelList modelsShard3_c52_g5 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x617450289))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 1 6 0x5953ce1c6 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207))))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g6_ok :
    ∃ ts, checkModelList modelsShard3_c52_g6 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d234b286 (.failContra10 2 1 6 0x55438c1c3)))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 3 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 6 2 (.triStar 7 0 (.failExc10 2 0 6 0x48b2891c6 (.failContra10 2 1 7 0x1551338d303))))
  ], by decide +kernel⟩

private theorem certsShard3_c52_g7_ok :
    ∃ ts, checkModelList modelsShard3_c52_g7 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 10 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d234b247 (.failContra10 2 1 6 0x55438c183)))),
    (.triStar 8 1 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x617450289))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b2891c5 (.failContra10 2 2 6 0x5d644c204)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c52` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c52_ok :
    ∃ ts, checkModelList modelsShard3_c52 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c52_g0_ok) certsShard3_c52_g1_ok) certsShard3_c52_g2_ok) certsShard3_c52_g3_ok) certsShard3_c52_g4_ok) certsShard3_c52_g5_ok) certsShard3_c52_g6_ok) certsShard3_c52_g7_ok

private theorem certsShard3_c53_g0_ok :
    ∃ ts, checkModelList modelsShard3_c53_g0 ts = true :=
  ⟨[
    (.triStar 10 0 (.triStar 4 2 (.failExc10 2 0 6 0x48b2891c5 (.failContra10 2 1 7 0x165133ce306)))),
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 8 1 (.triStar 6 0 (.failExc10 2 1 6 0x5953cc1c3 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51334c103 (.failContra10 2 1 6 0x54e207185)))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g1_ok :
    ∃ ts, checkModelList modelsShard3_c53_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 9 2 (.failExc10 2 0 6 0x4d238b285 (.failContra10 2 1 6 0x5943cc1c6)))),
    (.triStar 8 1 (.triStar 8 2 (.failExc10 2 1 6 0x59538c243 (.failContra10 2 2 6 0x61740d286)))),
    (.triStar 7 0 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x1349434c2c8 (.failContra10 2 2 6 0x5d640f289))))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g2_ok :
    ∃ ts, checkModelList modelsShard3_c53_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x5d640f289))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61640f289))),
    (.triStar 9 1 (.triStar 6 2 (.failExc10 2 0 7 0x1549334c2ca (.failContra10 2 1 6 0x58e247183))))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g3_ok :
    ∃ ts, checkModelList modelsShard3_c53_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 3 0 6 0x5d244b246 (.failContra10 3 1 6 0x59434c202)))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d207)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x5d640f289)))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g4_ok :
    ∃ ts, checkModelList modelsShard3_c53_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61640f289))),
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 1 6 0x59538d243 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x55438d206))))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g5_ok :
    ∃ ts, checkModelList modelsShard3_c53_g5 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 2 6 0x617450103)))),
    (.triStar 7 0 (.failExc10 2 1 6 0x54e246143 (.failContra10 2 2 6 0x5d644c204))),
    (.triStar 6 1 (.failExc10 2 0 6 0x51334b103 (.failContra10 2 1 6 0x54e207185))),
    (.triStar 6 2 (.triStar 5 1 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 1 6 0x55438c244))))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g6_ok :
    ∃ ts, checkModelList modelsShard3_c53_g6 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61640f289))),
    (.triStar 8 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 2 0 (.triStar 7 2 (.failExc10 3 0 6 0x5d1247142 (.failContra10 3 1 7 0x1551238c2c8)))),
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 7 0x144d538d307))))
  ], by decide +kernel⟩

private theorem certsShard3_c53_g7_ok :
    ∃ ts, checkModelList modelsShard3_c53_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 1 (.triStar 10 2 (.failExc10 2 1 6 0x51334c248 (.failContra10 2 2 7 0x1759540f38a))))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 10 1 (.failExc10 2 0 7 0x1449540e2c8 (.failContra10 2 1 6 0x5d63cd1c6))))),
    (.triStar 9 0 (.failExc10 3 1 6 0x5923cb204 (.failContra10 3 2 6 0x61544e285)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c53` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c53_ok :
    ∃ ts, checkModelList modelsShard3_c53 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c53_g0_ok) certsShard3_c53_g1_ok) certsShard3_c53_g2_ok) certsShard3_c53_g3_ok) certsShard3_c53_g4_ok) certsShard3_c53_g5_ok) certsShard3_c53_g6_ok) certsShard3_c53_g7_ok

end ClassicalSchur.TriangleRamseyFour62
