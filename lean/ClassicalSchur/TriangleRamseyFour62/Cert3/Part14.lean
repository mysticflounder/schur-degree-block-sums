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
# Mode-1 refutation certificates, shard 3, part 14 (chunks 32 to 33, 64 models, 267 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c32_g0_ok :
    ∃ ts, checkModelList modelsShard3_c32_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x54e207143))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c1c6)))),
    (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59538b207))))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g1_ok :
    ∃ ts, checkModelList modelsShard3_c32_g1 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x51344e206 (.failContra10 2 2 6 0x65840f144)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55434c207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55434c207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55434c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g2_ok :
    ∃ ts, checkModelList modelsShard3_c32_g2 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 1 (.triStar 3 2 (.triStar 9 2 (.failExc10 2 1 6 0x59538c183 (.erase10 2 0 11 18 1 7 0x1448f2ca247 (.failExc10 3 0 6 0x5922ce288 (.failContra10 3 1 6 0x5cd247102)))))))),
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207))))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g3_ok :
    ∃ ts, checkModelList modelsShard3_c32_g3 ts = true :=
  ⟨[
    (.triStar 9 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59438b203)))),
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 8 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x55438c143))))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g4_ok :
    ∃ ts, checkModelList modelsShard3_c32_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x55430b205)))),
    (.triStar 6 0 (.triStar 5 2 (.failExc10 2 0 6 0x51344e206 (.failContra10 2 1 6 0x59534b1c3)))),
    (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g5_ok :
    ∃ ts, checkModelList modelsShard3_c32_g5 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 9 0 (.triStar 3 2 (.triStar 7 1 (.triStar 9 2 (.failExc10 2 1 6 0x59538b203 (.erase10 2 0 12 18 1 7 0x1448f30a247 (.failExc10 3 0 6 0x59230e288 (.failContra10 3 1 6 0x5cd247102)))))))),
    (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g6_ok :
    ∃ ts, checkModelList modelsShard3_c32_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 5 1 (.triStar 9 0 (.failExc10 2 1 6 0x54e206143 (.failContra10 2 2 7 0x185d644d2c4)))),
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c206))))
  ], by decide +kernel⟩

private theorem certsShard3_c32_g7_ok :
    ∃ ts, checkModelList modelsShard3_c32_g7 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 3 1 (.failExc10 2 1 6 0x54e206143 (.failContra10 2 2 7 0x185d644d2c4)))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 9 1 (.triStar 7 2 (.triStar 8 1 (.failExc10 2 0 5 0x1348b283 (.failContra10 2 1 6 0x54c50d206))))))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 9 1 (.triStar 8 2 (.failExc10 3 0 7 0x1959240e287 (.failContra10 3 2 6 0x50f248142))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c32` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c32_ok :
    ∃ ts, checkModelList modelsShard3_c32 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c32_g0_ok) certsShard3_c32_g1_ok) certsShard3_c32_g2_ok) certsShard3_c32_g3_ok) certsShard3_c32_g4_ok) certsShard3_c32_g5_ok) certsShard3_c32_g6_ok) certsShard3_c32_g7_ok

private theorem certsShard3_c33_g0_ok :
    ∃ ts, checkModelList modelsShard3_c33_g0 ts = true :=
  ⟨[
    (.triStar 9 0 (.triStar 7 1 (.triStar 9 2 (.failExc10 2 0 7 0x1349438c288 (.failContra10 2 1 6 0x5d634b1c3))))),
    (.triStar 8 0 (.triStar 7 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x195d644f389)))),
    (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x195d644f389)))),
    (.triStar 6 1 (.triStar 9 0 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 6 0x55438c203))))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g1_ok :
    ∃ ts, checkModelList modelsShard3_c33_g1 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x185d640f389)))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x1759140f389))))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 6 0x59438b206)))),
    (.triStar 9 0 (.triStar 8 0 (.failExc10 2 1 6 0x59534b1c3 (.failContra10 2 2 6 0x6173cc184))))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g2_ok :
    ∃ ts, checkModelList modelsShard3_c33_g2 ts = true :=
  ⟨[
    (.triStar 9 0 (.triStar 4 2 (.failExc10 2 0 6 0x51344e205 (.failContra10 2 1 6 0x59534b1c3)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x51330a103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 6 0x55438b206)))),
    (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x51344e205 (.failContra10 2 2 6 0x65840f103))))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g3_ok :
    ∃ ts, checkModelList modelsShard3_c33_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.triStar 8 2 (.failExc10 2 0 7 0x154d240e287 (.failContra10 2 1 6 0x5d644c143))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 3 1 (.triStar 6 2 (.failExc10 2 1 7 0x1349430b288 (.failContra10 2 2 7 0x1759840f389)))))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x1759840f389)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207)))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g4_ok :
    ∃ ts, checkModelList modelsShard3_c33_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x55334b207))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x1759840f389)))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x1759840f389)))),
    (.triStar 4 0 (.triStar 8 1 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x16617391409))))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g5_ok :
    ∃ ts, checkModelList modelsShard3_c33_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 2 (.triStar 7 1 (.failExc10 2 0 7 0x155123cc289 (.failContra10 2 1 6 0x5d638d1c6))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207))))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g6_ok :
    ∃ ts, checkModelList modelsShard3_c33_g6 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59534b1c3)))),
    (.triStar 7 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x55434c207)))),
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 1 6 0x59538d1c5)))),
    (.triStar 6 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207))))
  ], by decide +kernel⟩

private theorem certsShard3_c33_g7_ok :
    ∃ ts, checkModelList modelsShard3_c33_g7 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca246 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 8 2 (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d244e286 (.failContra10 2 1 6 0x5d630b243))))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389)))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 2 7 0x185d640f389))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c33` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c33_ok :
    ∃ ts, checkModelList modelsShard3_c33 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c33_g0_ok) certsShard3_c33_g1_ok) certsShard3_c33_g2_ok) certsShard3_c33_g3_ok) certsShard3_c33_g4_ok) certsShard3_c33_g5_ok) certsShard3_c33_g6_ok) certsShard3_c33_g7_ok

end ClassicalSchur.TriangleRamseyFour62
