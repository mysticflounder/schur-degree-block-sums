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
# Mode-1 refutation certificates, shard 2, part 2 (chunks 4 to 5, 56 models, 396 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c4_g0_ok :
    ∃ ts, checkModelList modelsShard2_c4_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 2 (.triStar 6 0 (.triStar 2 2 (.failExc10 3 1 6 0x68a3cc204 (.failContra10 3 2 7 0xb554259602)))))),
    (.triStar 3 2 (.triStar 5 2 (.triStar 5 1 (.triStar 6 0 (.triStar 4 1 (.triStar 5 0 (.triStar 6 2 (.failExc10 2 0 9 0x155124cc2c740e (.erase10 2 1 9 25 3 4 0x657244 (.failExc10 3 1 7 0x185883cc284 (.failContra10 3 2 5 0xb657242))))))))))),
    (.triStar 5 2 (.triStar 6 0 (.failExc10 3 1 7 0x1955a3cc284 (.failContra10 3 2 9 0x184d25d12ce242)))),
    (.triStar 6 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 6 0x49444f305 (.failContra10 2 2 7 0xd71921b684)))))
  ], by decide +kernel⟩

private theorem certsShard2_c4_g1_ok :
    ∃ ts, checkModelList modelsShard2_c4_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x144d244f305 (.failContra10 2 2 7 0x1c69b24d204)))))),
    (.triStar 6 1 (.triStar 3 0 (.triStar 3 1 (.failExc10 2 0 7 0x1250c1cf445 (.failContra10 2 2 6 0x35c699204))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x54b5cc185 (.failContra10 2 2 10 0x71b69961039134f))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 3 0 (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x5d630b185 (.erase10 2 2 13 25 0 9 0x1c6586903913cd (.erase10 2 2 13 25 1 10 0x6dc6586903913cd (.erase10 2 2 13 26 1 7 0x1961139a3cd (.erase10 2 2 13 27 1 5 0x1c35b699 (.erase10 2 2 13 28 0 4 0x71a64d (.erase10 2 2 14 24 0 8 0x44e3d971a60d (.erase10 2 2 14 24 1 8 0x6da61140f38d (.erase10 2 2 14 25 0 6 0x3da65838d (.erase10 2 2 14 28 1 5 0xf71838d (.erase10 2 2 14 28 3 5 0xf71838d (.triStar 28 0 (.erase10 2 2 15 24 1 5 0x193d838d (.erase10 2 2 15 25 3 5 0x1960f38d (.erase10 2 2 17 25 1 5 0x1961138d (.erase10 2 2 17 25 3 4 0x6513cd (.triStar 17 0 (.failExc10 3 0 5 0x1a60f342 (.failContra10 3 1 5 0x1948e1c6))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c4_g2_ok :
    ∃ ts, checkModelList modelsShard2_c4_g2 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 0 (.triStar 4 1 (.triStar 4 2 (.failExc10 2 1 6 0x54b5cc185 (.erase10 2 0 8 19 3 4 0x513203 (.erase10 2 0 9 19 2 6 0x4c8247103 (.failExc10 3 1 7 0x1c4ce2c91c6 (.failContra10 3 2 9 0x1a61749044c204))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.triStar 6 2 (.triStar 5 0 (.triStar 6 0 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 2 8 0x65b61035138f (.erase10 2 1 10 21 0 7 0x1654c2ca185 (.failExc10 3 1 9 0x1765548944b288 (.erase10 3 2 7 28 3 6 0x71b4c7184 (.triStar 7 0 (.failExc10 5 1 6 0x6093ce202 (.failContra10 5 2 8 0x69771028d304))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 5 1 7 0x1465324e202 (.failContra10 5 2 9 0x156d85d028d304)))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.triStar 6 2 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 2 8 0x65b61038f351 (.erase10 2 1 10 21 0 7 0x1654c2ca185 (.failExc10 3 1 9 0x95165cb45b213 (.erase10 3 2 7 25 3 6 0x658487184 (.failExc10 4 1 8 0x55264930f287 (.erase10 4 2 14 19 1 6 0x6d1393205 (.erase10 4 2 14 19 3 4 0x4ce205 (.triStar 19 0 (.failExc10 5 1 6 0x6c93ce202 (.failContra10 5 2 7 0x1a55034c284)))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c4_g3_ok :
    ∃ ts, checkModelList modelsShard2_c4_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.failExc10 2 0 8 0x49350f1cd285 (.failContra10 2 2 9 0x1c69b650251303)))),
    (.triStar 4 1 (.triStar 6 1 (.failExc10 2 0 7 0x154cf287345 (.failContra10 2 2 7 0x1125b699303)))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 7 0x154cf287345 (.failContra10 2 2 8 0x71b650251303)))))),
    (.triStar 4 1 (.triStar 6 1 (.failExc10 2 0 7 0x154cd1cf285 (.failContra10 2 2 7 0x1c69125b303))))
  ], by decide +kernel⟩

private theorem certsShard2_c4_g4_ok :
    ∃ ts, checkModelList modelsShard2_c4_g4 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x135541d0385 (.failContra10 2 1 8 0x65758a2c9443))))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x144931d0385 (.failContra10 2 1 8 0x61758a4492c3))))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 6 0 (.triStar 3 1 (.failExc10 2 0 7 0x154d21d0385 (.failContra10 2 1 7 0x1859744b243)))))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x413554385 (.failContra10 2 1 4 0x6512c3))))))
  ], by decide +kernel⟩

private theorem certsShard2_c4_g5_ok :
    ∃ ts, checkModelList modelsShard2_c4_g5 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x1d03954944c5 (.failContra10 2 1 7 0x196112892c3))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.triStar 5 1 (.failExc10 2 0 8 0x20a2525544c3 (.failContra10 2 1 6 0x5d630b185)))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 6 2 (.triStar 6 1 (.failExc10 2 0 8 0x1ca2525544c3 (.failContra10 2 1 6 0x5d630b185)))))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1551348a2481c3 (.failContra10 2 1 6 0x5d630b185)))
  ], by decide +kernel⟩

private theorem certsShard2_c4_g6_ok :
    ∃ ts, checkModelList modelsShard2_c4_g6 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 0 (.triStar 3 2 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 1 7 0x1654e2ca206 (.failContra10 2 2 8 0x6da64c251403))))))),
    (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.failExc10 2 1 8 0x61654e2ca206 (.failContra10 2 2 8 0x69c651310243)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c4` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c4_ok :
    ∃ ts, checkModelList modelsShard2_c4 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c4_g0_ok) certsShard2_c4_g1_ok) certsShard2_c4_g2_ok) certsShard2_c4_g3_ok) certsShard2_c4_g4_ok) certsShard2_c4_g5_ok) certsShard2_c4_g6_ok

private theorem certsShard2_c5_g0_ok :
    ∃ ts, checkModelList modelsShard2_c5_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 1 7 0xb2156165c6 (.failContra10 2 2 7 0x1b651309403)))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 2 (.triStar 3 1 (.failExc10 2 0 7 0x125151d0385 (.failContra10 2 2 7 0x1a64f348286)))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 2 (.triStar 3 1 (.failExc10 2 0 7 0x141d3412385 (.failContra10 2 2 7 0x1970d20f286)))))),
    (.triStar 6 2 (.triStar 3 1 (.failExc10 2 0 7 0x154d21d0385 (.failContra10 2 2 9 0x1c6996cd3ca206))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g1_ok :
    ∃ ts, checkModelList modelsShard2_c5_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 2 (.triStar 6 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x413554385 (.failContra10 2 2 8 0x65c68f34a206))))))),
    (.triStar 3 2 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 0 7 0x104d2395505 (.failContra10 2 1 6 0x58a44b244))))),
    (.triStar 6 2 (.triStar 5 0 (.triStar 6 0 (.triStar 4 1 (.failExc10 2 0 8 0x40755348e505 (.failContra10 2 1 8 0x5995d128b244)))))),
    (.triStar 3 2 (.triStar 5 0 (.failExc10 2 0 9 0x135544901ce305 (.failContra10 2 1 7 0x185d644b244))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g2_ok :
    ∃ ts, checkModelList modelsShard2_c5_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 7 0x1448a247203 (.failContra10 2 1 6 0x5d630b184))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 8 0x4d548a1c9203 (.failContra10 2 1 6 0x5d630b184))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 7 0x1448a207243 (.failContra10 2 1 6 0x5d630b184))))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 8 0x4935111ce2c6 (.failContra10 2 1 9 0x166585c834c245))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g3_ok :
    ∃ ts, checkModelList modelsShard2_c5_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 0 7 0x125112c7386 (.failContra10 2 1 8 0x6165cd20c245))))))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 7 0x154d12c7386 (.failContra10 2 1 9 0x166585c834c245)))),
    (.triStar 3 1 (.triStar 4 1 (.failExc10 2 0 7 0x1354e307405 (.failContra10 2 1 9 0x166585ca44b244)))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x49350c1d0385 (.failContra10 2 1 9 0x1859764a44b244)))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g4_ok :
    ∃ ts, checkModelList modelsShard2_c5_g4 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x154d21d0385 (.failContra10 2 1 9 0x166585ca44b244)))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 8 0x4d448e307405 (.failContra10 2 2 8 0x69970d3c82c6))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x135521d0385 (.failContra10 2 2 7 0x1c6993cb206))))),
    (.triStar 3 1 (.triStar 4 1 (.failExc10 2 0 7 0x1348e1d4405 (.failContra10 2 2 7 0x1a64f3482c6))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g5_ok :
    ∃ ts, checkModelList modelsShard2_c5_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x151d3412385 (.failContra10 2 2 7 0x196cd3cb206)))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d41d13c4 (.failContra10 2 2 7 0x1a64e349203))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 7 0x151d34523c4 (.failContra10 2 2 6 0x65a388243))))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 8 0x4954d13073c4 (.failContra10 2 2 6 0x64e6c9203)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g6_ok :
    ∃ ts, checkModelList modelsShard2_c5_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x144d21d13c4 (.failContra10 2 2 8 0x65c6ce349203))))),
    (.triStar 3 2 (.triStar 2 1 (.failExc10 5 0 7 0x1361928e244 (.failContra10 5 1 9 0x1271a5501cf202)))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.triStar 2 2 (.triStar 4 2 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.triStar 3 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 1 (.triStar 3 1 (.failExc10 3 0 9 0xa51c491319398 (.erase10 3 1 11 19 2 6 0x69334b202 (.failExc10 2 0 9 0x144931cf29534b (.erase10 2 1 9 24 0 6 0x64c258385 (.erase10 2 1 9 24 3 4 0x60e245 (.triStar 24 2 (.erase10 2 1 12 23 0 7 0x195ce309143 (.erase10 2 1 12 23 2 6 0x65738c243 (.erase10 2 1 14 23 3 4 0x5ce303 (.failExc10 4 1 6 0x5d330b209 (.erase10 4 0 7 22 2 7 0x1c5913c7185 (.failExc10 5 0 7 0x155ca38b244 (.failContra10 5 1 7 0x1b59020f1c2)))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.triStar 4 2 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.triStar 3 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 1 (.triStar 3 1 (.failExc10 2 0 9 0xa49650f2d5353 (.erase10 2 1 9 23 2 6 0x5d838c245 (.erase10 2 1 12 23 2 6 0x65738c243 (.erase10 2 1 14 23 3 6 0x5ce309143 (.failExc10 3 0 8 0x5122915cc1ce (.erase10 3 1 8 19 0 6 0x54b213346 (.erase10 3 1 8 19 3 4 0x4cd206 (.triStar 19 2 (.erase10 3 1 11 21 3 6 0x54d2c8182 (.triStar 21 2 (.erase10 3 1 11 27 0 6 0x6cd54b202 (.erase10 3 1 13 27 3 4 0x6cd2c2 (.triStar 13 2 (.failExc10 5 0 7 0x135ca38b244 (.failContra10 5 1 8 0x6946d01cf202)))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c5_g7_ok :
    ∃ ts, checkModelList modelsShard2_c5_g7 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 1 8 0x5da64c20e245 (.failContra10 2 2 6 0x71b450103))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 6 2 (.triStar 3 1 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 9 0x124d650d2c728f (.failContra10 2 1 6 0x61738c245))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c5` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c5_ok :
    ∃ ts, checkModelList modelsShard2_c5 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c5_g0_ok) certsShard2_c5_g1_ok) certsShard2_c5_g2_ok) certsShard2_c5_g3_ok) certsShard2_c5_g4_ok) certsShard2_c5_g5_ok) certsShard2_c5_g6_ok) certsShard2_c5_g7_ok

end ClassicalSchur.TriangleRamseyFour62
