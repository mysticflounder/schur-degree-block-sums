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
# Mode-1 refutation certificates, shard 4, part 11 (chunks 32 to 33, 64 models, 355 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c32_g0_ok :
    ∃ ts, checkModelList modelsShard4_c32_g0 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 0 (.failExc10 2 0 6 0x5d530b103 (.failContra10 2 2 6 0x51338d44f))))))),
    (.triStar 2 2 (.triStar 2 0 (.failExc10 3 0 6 0x61540e247 (.failContra10 3 1 6 0x5d630b185)))),
    (.triStar 5 0 (.triStar 4 2 (.triStar 7 0 (.triStar 8 0 (.triStar 8 2 (.failExc10 2 0 6 0x65740e247 (.failContra10 2 1 5 0x16491303))))))),
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x5ca64b143 (.failContra10 2 1 6 0x59434c206))))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g1_ok :
    ∃ ts, checkModelList modelsShard4_c32_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.triStar 9 1 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 5 0x1958b283 (.failContra10 2 1 6 0x5d534c1c6))))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.triStar 8 2 (.triStar 7 2 (.failExc10 2 0 5 0x185cb283 (.failContra10 2 1 5 0x1648d306))))))),
    (.triStar 6 0 (.triStar 5 1 (.triStar 4 2 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x59234c207))))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 8 1 (.failExc10 2 1 6 0x60e206143 (.failContra10 2 2 7 0x154912d0344)))))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g2_ok :
    ∃ ts, checkModelList modelsShard4_c32_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 2 (.triStar 9 1 (.triStar 7 2 (.triStar 8 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x59234c206))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x58d207185)))))),
    (.triStar 6 1 (.failExc10 2 0 6 0x59430a103 (.failContra10 2 1 6 0x5cd207185))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 6 2 (.triStar 9 0 (.triStar 8 0 (.triStar 9 2 (.failExc10 2 0 7 0x1551940d287 (.failContra10 2 1 5 0x16491303))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g3_ok :
    ∃ ts, checkModelList modelsShard4_c32_g3 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 2 (.failExc10 2 0 6 0x58a64b143 (.failContra10 2 1 6 0x5d434c207)))),
    (.triStar 7 0 (.triStar 4 2 (.failExc10 2 0 6 0x5ca64b143 (.failContra10 2 1 6 0x55234c206)))),
    (.triStar 9 1 (.triStar 2 2 (.failExc10 4 1 6 0x65444b183 (.failContra10 4 2 6 0x5d23cd142)))),
    (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x5ca64b143 (.failContra10 2 1 6 0x55234c1c6))))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g4_ok :
    ∃ ts, checkModelList modelsShard4_c32_g4 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x5d530b103 (.failContra10 2 1 6 0x50d207185))),
    (.triStar 7 1 (.triStar 3 1 (.failExc10 2 1 6 0x50d207185 (.failContra10 2 2 7 0x1361140f389)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x5d530a103 (.failContra10 2 1 6 0x48d207185))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 2 1 6 0x48c591143 (.failContra10 2 2 6 0x61434b244))))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g5_ok :
    ∃ ts, checkModelList modelsShard4_c32_g5 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 8 2 (.triStar 5 1 (.failExc10 2 0 7 0x195943cd289 (.failContra10 2 1 6 0x5ce1c6143))))),
    (.triStar 9 1 (.triStar 4 2 (.triStar 5 1 (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 5 0x1958b283 (.failContra10 2 1 6 0x5d234c207))))))),
    (.triStar 8 1 (.failExc10 2 0 6 0x59430b103 (.failContra10 2 1 6 0x5cd207185))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 8 1 (.failExc10 2 1 6 0x5cd207185 (.failContra10 2 2 7 0x18512450389)))))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g6_ok :
    ∃ ts, checkModelList modelsShard4_c32_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.triStar 7 0 (.triStar 9 0 (.triStar 5 1 (.triStar 9 2 (.failExc10 2 0 7 0x1755238d288 (.failContra10 2 1 5 0x164d1303)))))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 8 1 (.triStar 9 2 (.failExc10 3 0 6 0x61530e287 (.failContra10 3 2 7 0x1448f2d0345)))))),
    (.triStar 4 2 (.triStar 9 1 (.triStar 7 2 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x4d234c206))))))),
    (.triStar 8 1 (.failExc10 2 0 6 0x5d530b103 (.failContra10 2 1 6 0x48d207185)))
  ], by decide +kernel⟩

private theorem certsShard4_c32_g7_ok :
    ∃ ts, checkModelList modelsShard4_c32_g7 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 4 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x48d207185 (.failContra10 2 2 7 0x136103d1389)))))),
    (.triStar 5 0 (.triStar 4 2 (.triStar 9 0 (.triStar 7 2 (.triStar 7 0 (.failExc10 2 0 6 0x65640e206 (.failContra10 2 1 5 0x15491303))))))),
    (.triStar 6 1 (.triStar 8 1 (.triStar 4 1 (.triStar 4 0 (.triStar 9 2 (.failExc10 3 0 6 0x61434e287 (.failContra10 3 2 6 0x5922d0305))))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x48d207185 (.failContra10 2 2 7 0x184d03d1389))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c32` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c32_ok :
    ∃ ts, checkModelList modelsShard4_c32 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c32_g0_ok) certsShard4_c32_g1_ok) certsShard4_c32_g2_ok) certsShard4_c32_g3_ok) certsShard4_c32_g4_ok) certsShard4_c32_g5_ok) certsShard4_c32_g6_ok) certsShard4_c32_g7_ok

private theorem certsShard4_c33_g0_ok :
    ∃ ts, checkModelList modelsShard4_c33_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 7 2 (.triStar 9 0 (.failExc10 3 0 6 0x5d540e206 (.failContra10 3 1 6 0x4d644d305))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 4 2 (.triStar 9 1 (.failExc10 2 0 7 0x1755128e347 (.failContra10 2 1 6 0x50b248183)))))),
    (.triStar 5 1 (.triStar 8 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 7 0x1650c34b283 (.failContra10 2 2 7 0x1255044f389)))))),
    (.triStar 9 0 (.triStar 7 0 (.triStar 4 0 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x65740e206 (.failContra10 2 1 5 0x16491303)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g1_ok :
    ∃ ts, checkModelList modelsShard4_c33_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x61240e206 (.failContra10 2 2 6 0x50f5cb247)))),
    (.triStar 6 1 (.triStar 8 1 (.triStar 7 2 (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 5 0x184913c5 (.failContra10 2 1 6 0x65540d183))))))),
    (.triStar 8 1 (.triStar 9 1 (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x61638c1c6))))))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 9 2 (.triStar 8 2 (.failExc10 2 0 5 0x185cb283 (.failContra10 2 1 6 0x4d238d1c6))))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g2_ok :
    ∃ ts, checkModelList modelsShard4_c33_g2 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 9 1 (.triStar 5 1 (.triStar 4 2 (.triStar 9 2 (.failExc10 2 0 5 0x1960b283 (.failContra10 2 1 6 0x5d538d1c6))))))),
    (.triStar 8 1 (.triStar 5 1 (.triStar 4 0 (.triStar 9 1 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 5 0x1960b283 (.failContra10 2 2 5 0x144d13c8)))))))),
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x59430a103 (.failContra10 2 1 6 0x5d238d1c5)))),
    (.triStar 9 1 (.triStar 5 1 (.triStar 4 2 (.triStar 8 1 (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 2 5 0x144d13c8))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g3_ok :
    ∃ ts, checkModelList modelsShard4_c33_g3 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 9 1 (.triStar 8 1 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x61638d185))))))),
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x59430a103 (.failContra10 2 1 6 0x5d238d185)))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 4 2 (.triStar 5 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x1858b283 (.failContra10 2 1 5 0x1548e346)))))))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 4 2 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x1960b283 (.failContra10 2 1 6 0x5d238d1c6)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g4_ok :
    ∃ ts, checkModelList modelsShard4_c33_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 1 6 0x48d54e1c6 (.failContra10 2 2 6 0x59344f248))),
    (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 6 0x6153ca205 (.failContra10 2 1 6 0x50c5cd247)))),
    (.triStar 4 0 (.failExc10 2 1 6 0x5d238d1c6 (.failContra10 2 2 6 0x4cf511248))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 5 0x16491303 (.failContra10 2 2 5 0x184cf2c4)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g5_ok :
    ∃ ts, checkModelList modelsShard4_c33_g5 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 8 1 (.triStar 9 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 5 0x1960b283 (.failContra10 2 1 6 0x5d238d1c5))))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x59430a103 (.failContra10 2 1 6 0x5d338d1c5)))),
    (.triStar 5 1 (.triStar 8 1 (.triStar 7 2 (.failExc10 2 0 6 0x59330b283 (.failContra10 2 1 6 0x5ce1c6144))))),
    (.triStar 5 1 (.triStar 4 0 (.triStar 5 2 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 6 0x65640a246 (.failContra10 2 1 5 0x17491303)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g6_ok :
    ∃ ts, checkModelList modelsShard4_c33_g6 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 7 0x1754a4523c5 (.failContra10 2 1 6 0x61440d183)))))),
    (.triStar 8 1 (.triStar 9 1 (.triStar 4 2 (.triStar 4 0 (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 2 5 0x144d13c8)))))))),
    (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x5d530b103 (.failContra10 2 1 6 0x61438d1c6)))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 7 0x1650c34b283 (.failContra10 2 1 6 0x48e1c6144)))))
  ], by decide +kernel⟩

private theorem certsShard4_c33_g7_ok :
    ∃ ts, checkModelList modelsShard4_c33_g7 ts = true :=
  ⟨[
    (.triStar 4 1 (.failExc10 2 0 6 0x61640a245 (.failContra10 2 1 9 0x1955349138d304))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 3 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 5 0x164913c4 (.failContra10 2 2 5 0x1850c2c3))))))),
    (.triStar 8 1 (.triStar 5 0 (.failExc10 2 0 6 0x5ca185103 (.failContra10 2 2 7 0x155134503c9)))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 6 0x5ca185103 (.failContra10 2 2 7 0x14553391409)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c33` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c33_ok :
    ∃ ts, checkModelList modelsShard4_c33 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c33_g0_ok) certsShard4_c33_g1_ok) certsShard4_c33_g2_ok) certsShard4_c33_g3_ok) certsShard4_c33_g4_ok) certsShard4_c33_g5_ok) certsShard4_c33_g6_ok) certsShard4_c33_g7_ok

end ClassicalSchur.TriangleRamseyFour62
