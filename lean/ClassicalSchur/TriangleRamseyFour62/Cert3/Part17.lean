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
# Mode-1 refutation certificates, shard 3, part 17 (chunks 38 to 39, 64 models, 279 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c38_g0_ok :
    ∃ ts, checkModelList modelsShard3_c38_g0 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 3 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55438d1c6)))),
    (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca206 (.failContra10 2 1 6 0x55434c243)))),
    (.triStar 8 1 (.triStar 4 0 (.triStar 7 0 (.triStar 9 1 (.triStar 5 1 (.triStar 4 2 (.triStar 5 0 (.triStar 9 2 (.failExc10 2 0 5 0x1348b283 (.failContra10 2 1 5 0x1654e346))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g1_ok :
    ∃ ts, checkModelList modelsShard3_c38_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 7 1 (.triStar 9 1 (.failExc10 2 0 6 0x4d23ca206 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 1 6 0x59538b1c3 (.failContra10 2 2 6 0x65840f144)))),
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g2_ok :
    ∃ ts, checkModelList modelsShard3_c38_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x59434c1c6)))),
    (.triStar 7 0 (.triStar 3 1 (.failExc10 2 1 6 0x54d246143 (.failContra10 2 2 7 0x185d644e2c4)))),
    (.triStar 8 1 (.triStar 5 1 (.triStar 4 0 (.triStar 9 1 (.triStar 4 2 (.triStar 7 0 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 0 5 0x1348b283 (.failContra10 2 1 5 0x1654e346)))))))))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g3_ok :
    ∃ ts, checkModelList modelsShard3_c38_g3 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 8 1 (.triStar 8 0 (.failExc10 2 0 7 0x1349534c289 (.failContra10 2 1 6 0x5d638b1c3))))),
    (.triStar 6 2 (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c5 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 6 1 (.triStar 6 2 (.triStar 7 0 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x51230a103 (.failContra10 2 1 5 0x1654e345))))))),
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x51330a103 (.failContra10 2 1 6 0x59538d1c5))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g4_ok :
    ∃ ts, checkModelList modelsShard3_c38_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 1 6 0x55434b244)))),
    (.triStar 6 1 (.triStar 5 2 (.triStar 9 2 (.triStar 3 1 (.failExc10 2 2 6 0x65840f103 (.erase10 2 0 17 18 2 7 0x1449134a245 (.failExc10 3 0 7 0x1849138f286 (.failContra10 3 2 6 0x54b248142)))))))),
    (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g5_ok :
    ∃ ts, checkModelList modelsShard3_c38_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 9 1 (.triStar 7 2 (.failExc10 2 0 7 0x1349534c288 (.failContra10 2 1 6 0x58b247183)))),
    (.triStar 5 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g6_ok :
    ∃ ts, checkModelList modelsShard3_c38_g6 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 3 1 (.triStar 7 2 (.triStar 9 0 (.failExc10 2 0 7 0x1349534c288 (.failContra10 2 2 7 0x1859744e2c4)))))),
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 2 0 (.triStar 5 2 (.triStar 2 1 (.failExc10 3 0 7 0x1759238d289 (.failContra10 3 1 6 0x51344c184))))),
    (.triStar 7 0 (.triStar 4 0 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c38_g7_ok :
    ∃ ts, checkModelList modelsShard3_c38_g7 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 4 0 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 1 6 0x54c247183))),
    (.triStar 7 0 (.triStar 4 0 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 7 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 1 6 0x59530b246))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c38` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c38_ok :
    ∃ ts, checkModelList modelsShard3_c38 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c38_g0_ok) certsShard3_c38_g1_ok) certsShard3_c38_g2_ok) certsShard3_c38_g3_ok) certsShard3_c38_g4_ok) certsShard3_c38_g5_ok) certsShard3_c38_g6_ok) certsShard3_c38_g7_ok

private theorem certsShard3_c39_g0_ok :
    ∃ ts, checkModelList modelsShard3_c39_g0 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d244a245 (.failContra10 2 2 6 0x6173cc184)))),
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x51330a103 (.failContra10 2 1 6 0x59538d185)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 1 6 0x54b247184))),
    (.triStar 7 0 (.triStar 6 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d244a245 (.failContra10 2 1 7 0x1759538d308)))))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g1_ok :
    ∃ ts, checkModelList modelsShard3_c39_g1 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 3 2 (.triStar 9 1 (.failExc10 2 1 6 0x59534b247 (.failContra10 2 2 6 0x658450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g2_ok :
    ∃ ts, checkModelList modelsShard3_c39_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c6 (.failContra10 2 2 6 0x65744f248))),
    (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 1 6 0x55434c247)))),
    (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c6 (.failContra10 2 2 6 0x65744f248)))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g3_ok :
    ∃ ts, checkModelList modelsShard3_c39_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 9 1 (.failExc10 2 0 6 0x4d23ca205 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d244a245 (.failContra10 2 1 6 0x55438b183)))),
    (.triStar 4 1 (.triStar 4 2 (.failExc10 2 1 6 0x5d644c143 (.failContra10 2 2 6 0x6583cb207)))),
    (.triStar 6 2 (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c5 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g4_ok :
    ∃ ts, checkModelList modelsShard3_c39_g4 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c5 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 3 1 (.triStar 6 0 (.failExc10 2 1 6 0x54c247143 (.failContra10 2 2 7 0x185d644e2c4)))),
    (.triStar 6 2 (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c5 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x51330a103 (.failContra10 2 1 6 0x59538d1c5))))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g5_ok :
    ∃ ts, checkModelList modelsShard3_c39_g5 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 8 2 (.triStar 7 1 (.failExc10 3 0 7 0x1751244e285 (.failContra10 3 1 6 0x65640c184))))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x144d230b283 (.failContra10 2 1 6 0x58e1c6144)))),
    (.triStar 5 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d23ca204 (.failContra10 2 1 6 0x55434b245)))),
    (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d244a244 (.failContra10 2 2 6 0x6173cd143))))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g6_ok :
    ∃ ts, checkModelList modelsShard3_c39_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 6 0x51240a246 (.failContra10 2 1 6 0x59544c103)))),
    (.triStar 3 1 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 7 0x144d244f385 (.failContra10 2 1 6 0x5d640d183))))),
    (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 7 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

private theorem certsShard3_c39_g7_ok :
    ∃ ts, checkModelList modelsShard3_c39_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 9 2 (.triStar 9 1 (.triStar 5 2 (.failExc10 2 0 7 0x1349534c288 (.failContra10 2 1 6 0x5d638b183))))),
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 5 2 (.triStar 4 0 (.failExc10 2 1 6 0x59538d1c6 (.failContra10 2 2 6 0x65744f248))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c39` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c39_ok :
    ∃ ts, checkModelList modelsShard3_c39 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c39_g0_ok) certsShard3_c39_g1_ok) certsShard3_c39_g2_ok) certsShard3_c39_g3_ok) certsShard3_c39_g4_ok) certsShard3_c39_g5_ok) certsShard3_c39_g6_ok) certsShard3_c39_g7_ok

end ClassicalSchur.TriangleRamseyFour62
