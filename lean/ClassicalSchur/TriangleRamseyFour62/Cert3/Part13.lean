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
# Mode-1 refutation certificates, shard 3, part 13 (chunks 30 to 31, 64 models, 269 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c30_g0_ok :
    ∃ ts, checkModelList modelsShard3_c30_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x59538c203)))),
    (.triStar 2 2 (.triStar 4 2 (.failExc10 3 0 6 0x5d53cd1c5 (.failContra10 3 1 6 0x59238a206)))),
    (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 6 0x59538c203 (.failContra10 2 2 6 0x61744b244)))),
    (.triStar 9 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.triStar 9 0 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 2 9 0x1561759140f34e))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g1_ok :
    ∃ ts, checkModelList modelsShard3_c30_g1 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 0 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 2 6 0x61638d44f))))))),
    (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x5d538b206)))),
    (.triStar 3 2 (.triStar 8 0 (.failExc10 2 1 6 0x59534b247 (.failContra10 2 2 6 0x6173cc184)))),
    (.triStar 2 2 (.triStar 2 0 (.failExc10 3 0 6 0x61640e247 (.failContra10 3 1 6 0x51330b185))))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g2_ok :
    ∃ ts, checkModelList modelsShard3_c30_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x59538b206)))),
    (.triStar 4 2 (.triStar 8 2 (.failExc10 2 0 6 0x4d240e247 (.failContra10 2 1 6 0x59544c143)))),
    (.triStar 5 0 (.triStar 7 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 1 7 0x144d230b288 (.failContra10 2 2 7 0x1759840f389)))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.triStar 6 2 (.failExc10 2 1 7 0x1549434c288 (.failContra10 2 2 7 0x1759840f389))))))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g3_ok :
    ∃ ts, checkModelList modelsShard3_c30_g3 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207))),
    (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 9 0x196165d140f389)),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207)))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g4_ok :
    ∃ ts, checkModelList modelsShard3_c30_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d23ca247 (.failContra10 2 1 6 0x59538c206)))),
    (.triStar 6 0 (.triStar 5 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 1 7 0x1349534b288 (.failContra10 2 2 7 0x185d640f389)))))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389)))),
    (.triStar 8 1 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389))))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g5_ok :
    ∃ ts, checkModelList modelsShard3_c30_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 8 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x195d644f389)))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389)))),
    (.triStar 5 0 (.triStar 8 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x195d644f389)))),
    (.triStar 4 1 (.triStar 6 2 (.failExc10 3 0 7 0x1849644e287 (.failContra10 3 1 6 0x5cd248102))))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g6_ok :
    ∃ ts, checkModelList modelsShard3_c30_g6 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389))))
  ], by decide +kernel⟩

private theorem certsShard3_c30_g7_ok :
    ∃ ts, checkModelList modelsShard3_c30_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55330b207))),
    (.triStar 3 0 (.triStar 9 1 (.triStar 8 1 (.triStar 3 2 (.triStar 2 1 (.failExc10 2 1 6 0x59538c1c6 (.erase10 2 0 10 19 1 7 0x144cf2ca248 (.erase10 2 0 11 18 1 7 0x1448f2ca248 (.failExc10 3 0 7 0x1549338c28b (.failContra10 3 1 6 0x5cd248102)))))))))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c30` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c30_ok :
    ∃ ts, checkModelList modelsShard3_c30 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c30_g0_ok) certsShard3_c30_g1_ok) certsShard3_c30_g2_ok) certsShard3_c30_g3_ok) certsShard3_c30_g4_ok) certsShard3_c30_g5_ok) certsShard3_c30_g6_ok) certsShard3_c30_g7_ok

private theorem certsShard3_c31_g0_ok :
    ∃ ts, checkModelList modelsShard3_c31_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x55430b1c3)))),
    (.triStar 8 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g1_ok :
    ∃ ts, checkModelList modelsShard3_c31_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x55438c1c5)))),
    (.triStar 7 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g2_ok :
    ∃ ts, checkModelList modelsShard3_c31_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x55438c1c5)))),
    (.triStar 7 2 (.triStar 9 0 (.triStar 4 2 (.triStar 8 0 (.triStar 5 0 (.failExc10 2 0 6 0x48a4cb143 (.failContra10 2 1 5 0x1550d306))))))),
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 2 (.triStar 7 1 (.triStar 9 2 (.failExc10 3 0 7 0x1749940d288 (.failContra10 3 1 6 0x61444b184)))))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g3_ok :
    ∃ ts, checkModelList modelsShard3_c31_g3 ts = true :=
  ⟨[
    (.triStar 9 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x1449344e286 (.failContra10 2 1 6 0x5d634b203))))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 7 2 (.triStar 3 1 (.failExc10 2 1 7 0x144d230b288 (.failContra10 2 2 7 0x1759840f389)))))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207)))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g4_ok :
    ∃ ts, checkModelList modelsShard3_c31_g4 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 3 0 6 0x61644e207 (.failContra10 3 1 6 0x5d434c242)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x1759840f389)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x1759840f389))))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g5_ok :
    ∃ ts, checkModelList modelsShard3_c31_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 8 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x196174503c9)))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x1759840f389)))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 8 0x5996113903c9)))),
    (.triStar 7 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cc289 (.failContra10 2 1 6 0x58e207183))))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g6_ok :
    ∃ ts, checkModelList modelsShard3_c31_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 5 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 8 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c31_g7_ok :
    ∃ ts, checkModelList modelsShard3_c31_g7 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 9 0 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59538b203)))),
    (.triStar 4 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x54e207143)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c31` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c31_ok :
    ∃ ts, checkModelList modelsShard3_c31 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c31_g0_ok) certsShard3_c31_g1_ok) certsShard3_c31_g2_ok) certsShard3_c31_g3_ok) certsShard3_c31_g4_ok) certsShard3_c31_g5_ok) certsShard3_c31_g6_ok) certsShard3_c31_g7_ok

end ClassicalSchur.TriangleRamseyFour62
