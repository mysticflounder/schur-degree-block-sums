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
# Mode-1 refutation certificates, shard 3, part 18 (chunks 40 to 41, 64 models, 270 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c40_g0_ok :
    ∃ ts, checkModelList modelsShard3_c40_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 1 6 0x59538c183)))),
    (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 7 1 (.triStar 6 1 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d244a245 (.failContra10 2 1 6 0x59534b203))))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g1_ok :
    ∃ ts, checkModelList modelsShard3_c40_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 4 0 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 9 2 (.triStar 6 0 (.failExc10 2 1 6 0x59538c143 (.failContra10 2 2 6 0x61744b1c4)))),
    (.triStar 6 2 (.triStar 6 0 (.failExc10 5 0 6 0x5d334c244 (.failContra10 5 2 6 0x61644e207))))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g2_ok :
    ∃ ts, checkModelList modelsShard3_c40_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 8 2 (.failExc10 2 0 7 0x144d230b283 (.failContra10 2 1 6 0x58e1c6144)))),
    (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d23ca204 (.failContra10 2 2 6 0x61744c1c3)))),
    (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d244a244 (.failContra10 2 1 6 0x59530b207)))),
    (.triStar 4 1 (.failExc10 2 0 6 0x4d240a245 (.failContra10 2 1 9 0x1759551138d304)))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g3_ok :
    ∃ ts, checkModelList modelsShard3_c40_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d244f1c4 (.failContra10 2 2 6 0x65830b248)))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51334b207))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 7 0x144d238b289 (.failContra10 2 1 6 0x58f207183))))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g4_ok :
    ∃ ts, checkModelList modelsShard3_c40_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 5 2 (.failExc10 3 1 6 0x61544b184 (.failContra10 3 2 6 0x4ce248142))),
    (.triStar 5 2 (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x51344f206 (.failContra10 2 1 7 0x185d538d2c3))))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55434c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g5_ok :
    ∃ ts, checkModelList modelsShard3_c40_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55434c207))),
    (.triStar 8 2 (.triStar 8 1 (.failExc10 2 0 6 0x51238a247 (.failContra10 2 1 6 0x5953cc183)))),
    (.triStar 8 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d238a247 (.failContra10 2 1 6 0x55430b205)))),
    (.triStar 6 0 (.triStar 5 2 (.failExc10 2 0 6 0x51344f206 (.failContra10 2 1 6 0x59534b1c3))))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g6_ok :
    ∃ ts, checkModelList modelsShard3_c40_g6 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206))),
    (.triStar 5 0 (.triStar 9 2 (.triStar 4 2 (.failExc10 2 0 6 0x51344f205 (.failContra10 2 1 7 0x1759534c2c7))))),
    (.triStar 8 1 (.triStar 6 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x19616450389)))),
    (.triStar 3 0 (.triStar 6 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 8 0x5976103d1389))))
  ], by decide +kernel⟩

private theorem certsShard3_c40_g7_ok :
    ∃ ts, checkModelList modelsShard3_c40_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.failExc10 2 0 7 0x154d438c2c9 (.failContra10 2 1 6 0x5d63cd1c6))))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 8 1 (.triStar 9 0 (.failExc10 2 1 6 0x5d63cd1c5 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 7 0x144d244f286 (.failContra10 2 2 6 0x650247144))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c40` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c40_ok :
    ∃ ts, checkModelList modelsShard3_c40 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c40_g0_ok) certsShard3_c40_g1_ok) certsShard3_c40_g2_ok) certsShard3_c40_g3_ok) certsShard3_c40_g4_ok) certsShard3_c40_g5_ok) certsShard3_c40_g6_ok) certsShard3_c40_g7_ok

private theorem certsShard3_c41_g0_ok :
    ∃ ts, checkModelList modelsShard3_c41_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x19616450389)))),
    (.triStar 8 1 (.triStar 8 2 (.failExc10 2 1 6 0x5d63cc183 (.failContra10 2 2 6 0x658450144)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 6 1 (.triStar 3 2 (.triStar 9 0 (.failExc10 2 0 6 0x4d238a247 (.failContra10 2 1 7 0x155173cd2c5)))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g1_ok :
    ∃ ts, checkModelList modelsShard3_c41_g1 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d244f286 (.failContra10 2 1 6 0x5d638b207))))),
    (.triStar 6 1 (.failExc10 2 0 6 0x51330a103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 5 1 (.triStar 9 0 (.failExc10 2 0 6 0x4d238a247 (.failContra10 2 1 6 0x5953cd184)))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 7 0x144d244f285 (.failContra10 2 1 6 0x61638b207)))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g2_ok :
    ∃ ts, checkModelList modelsShard3_c41_g2 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 7 0x144d238c289 (.failContra10 2 1 6 0x5d63cb1c3))))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 1 6 0x5d53cb1c6 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 5 1 (.triStar 9 2 (.failExc10 3 0 7 0x164933cd288 (.failContra10 3 1 6 0x511185102))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g3_ok :
    ∃ ts, checkModelList modelsShard3_c41_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 6 0x4d238a246 (.failContra10 2 1 7 0x175543cc2c7))))),
    (.triStar 4 2 (.triStar 5 0 (.failExc10 2 1 6 0x59538b206 (.failContra10 2 2 6 0x65840d244))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g4_ok :
    ∃ ts, checkModelList modelsShard3_c41_g4 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d238a246 (.failContra10 2 1 6 0x5943cb1c5)))),
    (.triStar 3 2 (.triStar 8 1 (.failExc10 2 1 6 0x5d538b206 (.failContra10 2 2 6 0x65840d245)))),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x1551338d2c7)))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 6 2 (.triStar 9 2 (.triStar 7 2 (.triStar 4 1 (.triStar 7 1 (.triStar 5 2 (.failExc10 3 0 9 0x126154cf44d28b (.failContra10 3 1 6 0x5d438c202))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g5_ok :
    ∃ ts, checkModelList modelsShard3_c41_g5 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x1449344f286 (.failContra10 2 1 6 0x5d638b1c3))))),
    (.triStar 3 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x59438c1c6)))),
    (.triStar 4 2 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55438c1c6)))),
    (.triStar 4 0 (.triStar 9 2 (.triStar 4 1 (.failExc10 3 0 7 0x184d244c287 (.failContra10 3 1 6 0x5d438d202)))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g6_ok :
    ∃ ts, checkModelList modelsShard3_c41_g6 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 5 1 (.triStar 4 2 (.triStar 6 1 (.triStar 9 2 (.triStar 8 2 (.failExc10 3 0 9 0x174d64903ce34a (.failContra10 3 1 6 0x511185102)))))))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 2 6 0x658450248))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 1 6 0x59538b183 (.failContra10 2 2 6 0x658450144)))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x59538d1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c41_g7_ok :
    ∃ ts, checkModelList modelsShard3_c41_g7 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 8 0 (.triStar 3 2 (.triStar 4 2 (.triStar 9 0 (.triStar 7 2 (.failExc10 2 0 6 0x48a248185 (.failContra10 2 1 9 0x154d45cd38c2cf)))))))),
    (.triStar 6 0 (.triStar 7 1 (.triStar 8 2 (.failExc10 2 0 7 0x1549444e284 (.failContra10 2 1 6 0x5d630b207))))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x1551638d307)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x59438c1c6))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c41` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c41_ok :
    ∃ ts, checkModelList modelsShard3_c41 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c41_g0_ok) certsShard3_c41_g1_ok) certsShard3_c41_g2_ok) certsShard3_c41_g3_ok) certsShard3_c41_g4_ok) certsShard3_c41_g5_ok) certsShard3_c41_g6_ok) certsShard3_c41_g7_ok

end ClassicalSchur.TriangleRamseyFour62
