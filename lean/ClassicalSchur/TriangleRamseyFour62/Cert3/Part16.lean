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
# Mode-1 refutation certificates, shard 3, part 16 (chunks 36 to 37, 64 models, 309 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c36_g0_ok :
    ∃ ts, checkModelList modelsShard3_c36_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 2 (.triStar 4 1 (.triStar 6 1 (.triStar 7 2 (.triStar 9 2 (.triStar 8 0 (.failExc10 2 1 6 0x59538d143 (.erase10 2 0 12 18 1 7 0x1448f30a246 (.erase10 2 2 16 23 1 7 0x185d140b204 (.failExc10 3 0 6 0x59230e287 (.failContra10 3 2 6 0x5d540d2c5)))))))))))),
    (.triStar 3 0 (.triStar 7 2 (.triStar 5 0 (.triStar 8 1 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 1 5 0x1654e343 (.failContra10 2 2 5 0x185d1404)))))))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c206)))),
    (.triStar 7 2 (.triStar 8 1 (.triStar 3 0 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 2 6 0x658450103 (.erase10 2 1 13 21 2 7 0x1754e34b1c5 (.failExc10 3 0 6 0x65740e206 (.failContra10 3 1 6 0x6153512c4)))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g1_ok :
    ∃ ts, checkModelList modelsShard3_c36_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 9 2 (.failExc10 2 0 7 0x1349438c287 (.failContra10 2 1 6 0x58b248183)))),
    (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x195d644f389)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 8 1 (.failExc10 2 0 6 0x51330b103 (.failContra10 2 1 6 0x54d207185)))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g2_ok :
    ∃ ts, checkModelList modelsShard3_c36_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 7 0x1755438c2c7))))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x54b248183 (.failContra10 2 2 7 0x1759940d304)))),
    (.triStar 6 1 (.triStar 3 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x185d640f389)))),
    (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d23ca245 (.failContra10 2 1 6 0x55434b1c4))))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g3_ok :
    ∃ ts, checkModelList modelsShard3_c36_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x51344e1c5 (.failContra10 2 1 6 0x54b248183))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d240e206 (.failContra10 2 1 6 0x5d644c143)))),
    (.triStar 5 0 (.triStar 4 2 (.triStar 9 0 (.triStar 7 2 (.failExc10 2 0 6 0x4d240e206 (.failContra10 2 1 4 0x5d1343)))))),
    (.triStar 6 1 (.triStar 4 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x185d640f389))))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g4_ok :
    ∃ ts, checkModelList modelsShard3_c36_g4 ts = true :=
  ⟨[
    (.triStar 7 1 (.failExc10 2 0 6 0x5122ca103 (.failContra10 2 1 6 0x54d207185))),
    (.triStar 3 0 (.triStar 3 2 (.triStar 6 1 (.triStar 8 1 (.triStar 5 0 (.triStar 9 2 (.failExc10 2 1 6 0x59538c1c3 (.erase10 2 0 13 18 1 7 0x1448f34a246 (.erase10 2 2 16 23 1 7 0x185d140b204 (.failExc10 3 0 6 0x59234e287 (.failContra10 3 2 7 0x175503cc2c5))))))))))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 7 2 (.triStar 9 1 (.triStar 6 2 (.triStar 8 2 (.failExc10 2 0 5 0x144cf346 (.failContra10 2 1 5 0x1654e303)))))))),
    (.triStar 7 0 (.triStar 6 1 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x195d644f389))))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g5_ok :
    ∃ ts, checkModelList modelsShard3_c36_g5 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 4 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 8 0x6165d03d1389)))),
    (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x59538c1c3 (.failContra10 2 2 6 0x61744b204)))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 1 6 0x5d538b1c5 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 6 1 (.triStar 3 0 (.failExc10 2 1 6 0x54d207185 (.failContra10 2 2 7 0x185d640f389))))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g6_ok :
    ∃ ts, checkModelList modelsShard3_c36_g6 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 7 2 (.triStar 9 0 (.failExc10 3 0 6 0x65640e206 (.failContra10 3 1 7 0x184d744d305))))),
    (.triStar 6 1 (.triStar 9 2 (.failExc10 2 0 7 0x1349438d287 (.failContra10 2 1 6 0x58b248183)))),
    (.triStar 4 2 (.triStar 6 0 (.failExc10 2 1 6 0x59538b1c5 (.failContra10 2 2 6 0x61744c203)))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 9 2 (.failExc10 2 0 7 0x1349438d287 (.failContra10 2 1 6 0x5d630b248)))))
  ], by decide +kernel⟩

private theorem certsShard3_c36_g7_ok :
    ∃ ts, checkModelList modelsShard3_c36_g7 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 7 2 (.failExc10 3 0 6 0x65640e206 (.failContra10 3 2 6 0x5533cd242)))),
    (.triStar 5 1 (.triStar 4 1 (.triStar 6 1 (.triStar 7 2 (.triStar 7 1 (.failExc10 2 0 6 0x51228c2c3 (.failContra10 2 2 7 0x1758e4503c9))))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 0 (.triStar 7 2 (.failExc10 2 0 7 0x144d230b283 (.failContra10 2 2 7 0x195d644f389)))))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d23ca244 (.failContra10 2 1 6 0x59438b1c5))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c36` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c36_ok :
    ∃ ts, checkModelList modelsShard3_c36 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c36_g0_ok) certsShard3_c36_g1_ok) certsShard3_c36_g2_ok) certsShard3_c36_g3_ok) certsShard3_c36_g4_ok) certsShard3_c36_g5_ok) certsShard3_c36_g6_ok) certsShard3_c36_g7_ok

private theorem certsShard3_c37_g0_ok :
    ∃ ts, checkModelList modelsShard3_c37_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 6 0x59530b248 (.failContra10 2 2 6 0x6173cd143)))),
    (.triStar 8 1 (.triStar 9 0 (.triStar 5 1 (.triStar 7 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 5 0x13490386 (.failContra10 2 1 5 0x16551303)))))))))),
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d240e206 (.failContra10 2 1 6 0x59544c103)))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x51240e206 (.failContra10 2 2 6 0x6583cb247))))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g1_ok :
    ∃ ts, checkModelList modelsShard3_c37_g1 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d244f205 (.failContra10 2 1 6 0x59540d183)))),
    (.triStar 6 0 (.triStar 3 0 (.triStar 7 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 5 2 (.triStar 7 2 (.triStar 6 2 (.failExc10 2 1 9 0x125544ce34c2ca (.failContra10 2 2 6 0x65744f248))))))))))),
    (.triStar 5 0 (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x1651338c2c7)))),
    (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x1551334c2c7))))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g2_ok :
    ∃ ts, checkModelList modelsShard3_c37_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 9 1 (.failExc10 2 1 6 0x59534b243 (.failContra10 2 2 6 0x658450144)))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x164d538d2c7)))),
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x164d538d2c7)))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x1551638d307))))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g3_ok :
    ∃ ts, checkModelList modelsShard3_c37_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x144d538d2c7)))),
    (.triStar 9 1 (.triStar 5 2 (.failExc10 2 0 7 0x1349530b288 (.failContra10 2 1 6 0x58d247183)))),
    (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x59438c1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g4_ok :
    ∃ ts, checkModelList modelsShard3_c37_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x59438c1c6)))),
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 2 6 0x65744f248)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca206 (.failContra10 2 1 6 0x54d247143)))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g5_ok :
    ∃ ts, checkModelList modelsShard3_c37_g5 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 9 1 (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 5 0x1348b283 (.failContra10 2 1 6 0x59438c1c6))))))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x59438c1c6)))),
    (.triStar 7 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23ca206 (.failContra10 2 1 6 0x59534b245)))),
    (.triStar 6 2 (.triStar 2 1 (.failExc10 3 0 7 0x1759238c289 (.failContra10 3 1 6 0x4d11c6102))))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g6_ok :
    ∃ ts, checkModelList modelsShard3_c37_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x144d638c2c7)))),
    (.triStar 5 0 (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x144d638c2c7)))),
    (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 7 0x1551338d2c7)))),
    (.triStar 6 0 (.triStar 9 1 (.failExc10 2 1 6 0x59534c243 (.failContra10 2 2 6 0x658450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c37_g7_ok :
    ∃ ts, checkModelList modelsShard3_c37_g7 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 5 1 (.triStar 4 2 (.triStar 9 2 (.triStar 8 2 (.failExc10 2 0 5 0x1348b283 (.failContra10 2 1 4 0x554387)))))))),
    (.triStar 3 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x59538d1c6)))),
    (.triStar 4 2 (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55438d1c6))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c37` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c37_ok :
    ∃ ts, checkModelList modelsShard3_c37 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c37_g0_ok) certsShard3_c37_g1_ok) certsShard3_c37_g2_ok) certsShard3_c37_g3_ok) certsShard3_c37_g4_ok) certsShard3_c37_g5_ok) certsShard3_c37_g6_ok) certsShard3_c37_g7_ok

end ClassicalSchur.TriangleRamseyFour62
