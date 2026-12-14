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
# Mode-1 refutation certificates, shard 3, part 15 (chunks 34 to 35, 64 models, 255 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c34_g0_ok :
    ∃ ts, checkModelList modelsShard3_c34_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389)))),
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d6450389)))),
    (.triStar 8 1 (.triStar 8 2 (.failExc10 2 1 6 0x5d638c183 (.failContra10 2 2 6 0x658450144)))),
    (.triStar 7 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g1_ok :
    ∃ ts, checkModelList modelsShard3_c34_g1 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 7 0x1655434c2c3))))),
    (.triStar 4 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g2_ok :
    ∃ ts, checkModelList modelsShard3_c34_g2 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59538c143)))),
    (.triStar 7 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 8 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59538c143))))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g3_ok :
    ∃ ts, checkModelList modelsShard3_c34_g3 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 1 (.triStar 8 2 (.triStar 6 0 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 7 0x1759438c2c5))))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d244e286 (.failContra10 2 1 6 0x58b2481c3)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g4_ok :
    ∃ ts, checkModelList modelsShard3_c34_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 1 6 0x59534b183 (.failContra10 2 2 6 0x658450144)))),
    (.triStar 4 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g5_ok :
    ∃ ts, checkModelList modelsShard3_c34_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 9 1 (.triStar 2 2 (.failExc10 4 1 6 0x61744b183 (.failContra10 4 2 6 0x5543cd142)))),
    (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g6_ok :
    ∃ ts, checkModelList modelsShard3_c34_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 0 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x61744b204)))),
    (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 5 0 (.triStar 6 0 (.failExc10 4 1 6 0x65640d1c3 (.failContra10 4 2 6 0x5d338c242)))),
    (.triStar 6 1 (.failExc10 2 1 6 0x5cb2481c3 (.failContra10 2 2 6 0x65840f144)))
  ], by decide +kernel⟩

private theorem certsShard3_c34_g7_ok :
    ∃ ts, checkModelList modelsShard3_c34_g7 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x195d644f389)))),
    (.triStar 8 1 (.triStar 5 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x18597450389)))),
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 2 6 0x61744b204)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c34` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c34_ok :
    ∃ ts, checkModelList modelsShard3_c34 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c34_g0_ok) certsShard3_c34_g1_ok) certsShard3_c34_g2_ok) certsShard3_c34_g3_ok) certsShard3_c34_g4_ok) certsShard3_c34_g5_ok) certsShard3_c34_g6_ok) certsShard3_c34_g7_ok

private theorem certsShard3_c35_g0_ok :
    ∃ ts, checkModelList modelsShard3_c35_g0 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 7 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 7 0x1651738c2c6))))),
    (.triStar 8 1 (.triStar 9 2 (.failExc10 2 0 7 0x1549444d285 (.failContra10 2 1 6 0x58b2481c3)))),
    (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x176163d0389))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g1_ok :
    ∃ ts, checkModelList modelsShard3_c35_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x51330a103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 2 6 0x61744c203)))),
    (.triStar 7 0 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 7 0x144d244e285 (.failContra10 2 1 6 0x5d630b248))))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 2 1 6 0x59544c143 (.failContra10 2 2 6 0x65734b244))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g2_ok :
    ∃ ts, checkModelList modelsShard3_c35_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207))),
    (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c1c6))),
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c207))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g3_ok :
    ∃ ts, checkModelList modelsShard3_c35_g3 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 3 2 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 0 7 0x155123cd289 (.failContra10 2 1 6 0x5d638b1c3))))),
    (.triStar 4 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c207))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g4_ok :
    ∃ ts, checkModelList modelsShard3_c35_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 8 2 (.failExc10 2 0 7 0x155123cd289 (.failContra10 2 1 6 0x58e1c6143)))),
    (.triStar 4 2 (.triStar 6 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 5 2 (.triStar 8 2 (.triStar 6 1 (.failExc10 2 0 7 0x155123cd289 (.failContra10 2 1 6 0x5d638b1c6))))),
    (.triStar 8 2 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 8 0x51254e311287 (.failContra10 2 1 6 0x5d634b243)))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g5_ok :
    ∃ ts, checkModelList modelsShard3_c35_g5 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 9 0 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 6 0x59538c1c3)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 6 0x5d538b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g6_ok :
    ∃ ts, checkModelList modelsShard3_c35_g6 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 0 (.failExc10 2 1 6 0x59534b243 (.failContra10 2 2 6 0x6173cc184)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x1759840f389)))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 7 0x144d240e348 (.failContra10 2 1 6 0x5d644c143))))),
    (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c35_g7_ok :
    ∃ ts, checkModelList modelsShard3_c35_g7 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 8 1 (.triStar 9 0 (.failExc10 2 1 6 0x5d538b1c3 (.failContra10 2 2 6 0x658450144)))),
    (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c35` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c35_ok :
    ∃ ts, checkModelList modelsShard3_c35 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c35_g0_ok) certsShard3_c35_g1_ok) certsShard3_c35_g2_ok) certsShard3_c35_g3_ok) certsShard3_c35_g4_ok) certsShard3_c35_g5_ok) certsShard3_c35_g6_ok) certsShard3_c35_g7_ok

end ClassicalSchur.TriangleRamseyFour62
