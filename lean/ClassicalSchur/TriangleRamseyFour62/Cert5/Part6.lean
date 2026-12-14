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
# Mode-1 refutation certificates, shard 5, part 6 (chunks 10 to 11, 64 models, 279 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c10_g0_ok :
    ∃ ts, checkModelList modelsShard5_c10_g0 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x185123cc284))))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x65244a247 (.failContra10 2 2 6 0x61340b206)))),
    (.triStar 8 2 (.triStar 6 0 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 7 0x144973cc284)))),
    (.triStar 8 2 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x184943cc284)))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g1_ok :
    ∃ ts, checkModelList modelsShard5_c10_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 1 (.failExc10 2 0 6 0x65244a247 (.failContra10 2 2 6 0x61340b185)))),
    (.triStar 4 1 (.triStar 9 2 (.failExc10 2 0 7 0x1755240f288 (.failContra10 2 1 6 0x60e246103)))),
    (.triStar 8 2 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 2 6 0x610206144))),
    (.triStar 8 2 (.triStar 5 2 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 6 0x6123ca184))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g2_ok :
    ∃ ts, checkModelList modelsShard5_c10_g2 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 5 2 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 6 0x55234a184)))),
    (.triStar 7 2 (.failExc10 3 0 6 0x61640f202 (.failContra10 3 1 6 0x5d438c244))),
    (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 7 0x1755240f288 (.failContra10 2 1 6 0x61438c244)))),
    (.triStar 9 2 (.triStar 5 2 (.triStar 9 0 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 7 0x154d234b286)))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g3_ok :
    ∃ ts, checkModelList modelsShard5_c10_g3 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 7 2 (.failExc10 3 0 6 0x61740f202 (.failContra10 3 1 6 0x59238a144)))),
    (.triStar 4 0 (.triStar 7 2 (.failExc10 3 0 6 0x61640f202 (.failContra10 3 1 6 0x5d238a245)))),
    (.triStar 7 2 (.failExc10 2 0 6 0x65644e183 (.failContra10 2 1 6 0x5d53cd244))),
    (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 1 6 0x55234a244))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g4_ok :
    ∃ ts, checkModelList modelsShard5_c10_g4 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x65644e183 (.failContra10 2 1 7 0x175523cd289)))),
    (.triStar 4 1 (.triStar 7 0 (.failExc10 2 1 6 0x55330b203 (.failContra10 2 2 6 0x5d444d185)))),
    (.triStar 7 2 (.failExc10 6 0 6 0x55234a102 (.failContra10 6 1 6 0x5d1248143))),
    (.triStar 5 0 (.triStar 8 0 (.failExc10 3 1 6 0x51230a1c2 (.failContra10 3 2 6 0x65538d244))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g5_ok :
    ∃ ts, checkModelList modelsShard5_c10_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 1 (.failExc10 2 0 6 0x65240a247 (.failContra10 2 1 6 0x5d338b205)))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 6 0x5d63ce144)))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 6 0x5d63ce144)))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 6 0x5d63ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g6_ok :
    ∃ ts, checkModelList modelsShard5_c10_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 1 (.triStar 6 2 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 7 0x175923ce284))))),
    (.triStar 9 2 (.triStar 8 1 (.triStar 8 0 (.failExc10 2 0 6 0x5d444d243 (.failContra10 2 1 7 0x164d23cb284))))),
    (.triStar 7 0 (.triStar 5 2 (.failExc10 2 0 6 0x55234a248 (.failContra10 2 2 6 0x61440c185)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444d243 (.failContra10 2 1 6 0x5923ca1c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c10_g7_ok :
    ∃ ts, checkModelList modelsShard5_c10_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 8 1 (.triStar 5 2 (.triStar 8 2 (.triStar 7 2 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 9 0x165d448f31038a (.failContra10 2 1 6 0x61334b243))))))))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 6 0x5d63ce144)))),
    (.triStar 5 2 (.triStar 7 0 (.failExc10 2 0 6 0x55234a248 (.failContra10 2 1 6 0x5d63ce103)))),
    (.triStar 3 1 (.failExc10 2 1 6 0x60d246103 (.failContra10 2 2 6 0x55344b1c5)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c10` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c10_ok :
    ∃ ts, checkModelList modelsShard5_c10 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c10_g0_ok) certsShard5_c10_g1_ok) certsShard5_c10_g2_ok) certsShard5_c10_g3_ok) certsShard5_c10_g4_ok) certsShard5_c10_g5_ok) certsShard5_c10_g6_ok) certsShard5_c10_g7_ok

private theorem certsShard5_c11_g0_ok :
    ∃ ts, checkModelList modelsShard5_c11_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 9 1 (.failExc10 2 0 9 0x165d250c40f28e (.failContra10 2 1 6 0x60d246103)))))))),
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 6 0x5d63ce144)))),
    (.triStar 7 1 (.triStar 8 2 (.triStar 7 0 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 7 0x144973cc284))))),
    (.triStar 5 2 (.triStar 7 0 (.triStar 7 1 (.failExc10 2 0 6 0x61544d243 (.failContra10 2 1 7 0x175123cc284)))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g1_ok :
    ∃ ts, checkModelList modelsShard5_c11_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 6 0x5d63ce144)))),
    (.triStar 7 1 (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 7 0x144973cc284))))),
    (.triStar 7 1 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 0 6 0x61544d243 (.failContra10 2 1 7 0x175123cc284))))),
    (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 6 0x55234a247 (.failContra10 2 2 6 0x61340b206))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g2_ok :
    ∃ ts, checkModelList modelsShard5_c11_g2 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 7 0x144973cc284))))),
    (.triStar 7 0 (.triStar 6 2 (.triStar 7 1 (.failExc10 2 0 6 0x61544d243 (.failContra10 2 1 7 0x174943cc284))))),
    (.triStar 8 1 (.triStar 2 0 (.failExc10 3 0 6 0x61540d1c4 (.failContra10 3 1 6 0x65244a205)))),
    (.triStar 7 1 (.triStar 4 2 (.triStar 6 2 (.triStar 6 0 (.triStar 8 2 (.triStar 5 2 (.triStar 9 0 (.failExc10 2 0 6 0x65544d243 (.failContra10 2 1 9 0x144d25ce3cc2ca)))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g3_ok :
    ∃ ts, checkModelList modelsShard5_c11_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 7 0x175523d0288 (.failContra10 2 1 6 0x65434c243))))),
    (.triStar 9 2 (.triStar 7 2 (.failExc10 3 0 6 0x5d640f202 (.failContra10 3 1 6 0x61234a144)))),
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x65444c248 (.failContra10 2 1 6 0x5d63ce144)))),
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x65444c248 (.failContra10 2 1 6 0x5d63ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g4_ok :
    ∃ ts, checkModelList modelsShard5_c11_g4 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 7 2 (.failExc10 2 0 6 0x65444c248 (.failContra10 2 2 6 0x61540d185)))),
    (.triStar 9 1 (.triStar 7 2 (.failExc10 3 1 6 0x55244a182 (.failContra10 3 2 6 0x5d338b1c5)))),
    (.triStar 3 2 (.triStar 6 2 (.failExc10 2 0 6 0x65444c248 (.failContra10 2 1 6 0x59238a1c4)))),
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x65444c248 (.failContra10 2 1 6 0x5d63ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g5_ok :
    ∃ ts, checkModelList modelsShard5_c11_g5 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 8 0 (.failExc10 3 0 6 0x61740f204 (.failContra10 3 2 6 0x59338b245)))),
    (.triStar 3 0 (.failExc10 2 0 6 0x6512481c3 (.failContra10 2 1 6 0x5d63ce144))),
    (.triStar 3 1 (.failExc10 2 0 6 0x65244a207 (.failContra10 2 2 6 0x55334b185))),
    (.triStar 7 0 (.triStar 7 2 (.triStar 9 2 (.failExc10 2 0 6 0x65740f203 (.failContra10 2 1 7 0x135922cd285)))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g6_ok :
    ∃ ts, checkModelList modelsShard5_c11_g6 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x65244a207 (.failContra10 2 1 7 0x1651338c2c6))))),
    (.triStar 5 2 (.triStar 9 0 (.failExc10 2 1 7 0x1651344d284 (.failContra10 2 2 6 0x54e246143)))),
    (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x651248183 (.failContra10 2 1 7 0x154973cd284)))),
    (.triStar 9 1 (.triStar 9 0 (.failExc10 2 0 6 0x65244a206 (.failContra10 2 2 6 0x51330b1c5))))
  ], by decide +kernel⟩

private theorem certsShard5_c11_g7_ok :
    ∃ ts, checkModelList modelsShard5_c11_g7 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x1859240f287 (.failContra10 2 1 6 0x54c248103)))),
    (.triStar 9 1 (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x65244a206 (.failContra10 2 1 7 0x154d73cd2c3))))),
    (.triStar 9 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x1649940e287 (.failContra10 2 1 6 0x55330b203))))),
    (.triStar 6 2 (.triStar 6 0 (.failExc10 3 0 6 0x61740f204 (.failContra10 3 2 6 0x55334b245))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c11` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c11_ok :
    ∃ ts, checkModelList modelsShard5_c11 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c11_g0_ok) certsShard5_c11_g1_ok) certsShard5_c11_g2_ok) certsShard5_c11_g3_ok) certsShard5_c11_g4_ok) certsShard5_c11_g5_ok) certsShard5_c11_g6_ok) certsShard5_c11_g7_ok

end ClassicalSchur.TriangleRamseyFour62
