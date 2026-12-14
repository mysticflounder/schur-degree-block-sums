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
# Mode-1 refutation certificates, shard 3, part 7 (chunks 17 to 19, 83 models, 545 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c17_g0_ok :
    ∃ ts, checkModelList modelsShard3_c17_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 7 0x155133cd2c7 (.failContra10 2 1 6 0x5d638c185))))),
    (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 8 1 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 8 0x49454d2c93c7 (.failContra10 2 2 6 0x699450103))))),
    (.triStar 3 2 (.triStar 6 1 (.failExc10 2 1 6 0x61734a207 (.failContra10 2 2 6 0x69940f144))))
  ], by decide +kernel⟩

private theorem certsShard3_c17_g1_ok :
    ∃ ts, checkModelList modelsShard3_c17_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 6 0x5122c9103 (.failContra10 2 1 6 0x54c207185))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 8 0 (.triStar 5 1 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 9 0x166585d140f34e)))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x59530b183))),
    (.triStar 2 0 (.triStar 5 1 (.triStar 8 1 (.triStar 6 1 (.triStar 7 2 (.triStar 7 1 (.triStar 3 0 (.triStar 5 0 (.triStar 4 0 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 23 3 8 0x6566113ce5cd (.erase10 2 2 13 24 1 8 0x40e3d95985cd (.erase10 2 2 13 25 3 6 0x3d958e5cd (.erase10 2 2 14 22 3 8 0x59961140f38d (.erase10 2 2 15 22 1 5 0x173d638d (.failExc10 3 0 5 0x1858f342 (.failContra10 3 1 7 0x1551230b246)))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c17_g2_ok :
    ∃ ts, checkModelList modelsShard3_c17_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.triStar 8 0 (.triStar 8 1 (.triStar 4 0 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 22 3 9 0x1765858f45038d (.erase10 2 2 13 24 0 8 0x5d66103d138d (.erase10 2 2 13 24 3 7 0x1a61640f38d (.erase10 2 2 14 23 3 5 0x1760f38d (.erase10 2 2 14 24 3 4 0x61138d (.triStar 24 1 (.erase10 2 2 15 22 0 5 0x173d638d (.erase10 2 2 17 22 3 6 0x59140f38d (.triStar 17 1 (.failExc10 3 0 6 0x59538c142 (.failContra10 3 1 6 0x5d2349207))))))))))))))))))))),
    (.triStar 8 0 (.triStar 8 1 (.triStar 2 1 (.failExc10 3 0 8 0x49954e251305 (.failContra10 3 1 6 0x61334a1c2))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 7 0x1755838b286))))),
    (.triStar 7 1 (.failExc10 2 0 6 0x5122c9103 (.failContra10 2 1 6 0x54c207185)))
  ], by decide +kernel⟩

private theorem certsShard3_c17_g3_ok :
    ∃ ts, checkModelList modelsShard3_c17_g3 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 6 1 (.triStar 5 1 (.triStar 7 1 (.triStar 3 0 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 22 3 9 0x185d958f45038d (.erase10 2 2 13 24 0 8 0x5d85903d138d (.erase10 2 2 13 24 3 8 0x5d960f39140d (.erase10 2 2 13 25 3 6 0x3d95ce58d (.erase10 2 2 14 23 3 5 0x1761138d (.erase10 2 2 14 24 3 4 0x61138d (.triStar 24 1 (.erase10 2 2 14 25 1 5 0x195d638d (.erase10 2 2 14 25 3 4 0x65738d (.erase10 2 2 15 22 0 5 0x173d638d (.erase10 2 2 15 24 0 6 0x41858f38d (.erase10 2 2 16 24 3 6 0x61140f38d (.triStar 24 0 (.erase10 2 2 17 22 3 6 0x59140f38d (.triStar 17 1 (.erase10 2 2 17 25 3 4 0x65140e (.triStar 17 0 (.failExc10 3 0 6 0x59538c142 (.failContra10 3 2 6 0x65340b184))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 4 0 (.failExc10 2 1 6 0x59538c184 (.failContra10 2 2 7 0x1a61740b288))))),
    (.triStar 7 1 (.triStar 4 0 (.triStar 6 1 (.triStar 8 1 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 9 0x185976513d034e)))))))),
    (.triStar 5 2 (.triStar 5 1 (.triStar 7 2 (.failExc10 4 0 8 0x4964d024d306 (.failContra10 4 1 6 0x6143cb202)))))
  ], by decide +kernel⟩

private theorem certsShard3_c17_g4_ok :
    ∃ ts, checkModelList modelsShard3_c17_g4 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 7 0x12513251385 (.failContra10 2 1 6 0x5d634a207))))),
    (.triStar 6 1 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x54c207185))),
    (.triStar 6 1 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x54c207185))),
    (.triStar 2 2 (.triStar 5 2 (.failExc10 3 0 6 0x65444f206 (.failContra10 3 1 6 0x69840b1c4))))
  ], by decide +kernel⟩

private theorem certsShard3_c17_g5_ok :
    ∃ ts, checkModelList modelsShard3_c17_g5 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 7 0x12513251385 (.failContra10 2 1 6 0x61634a207))))),
    (.triStar 6 2 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 1 6 0x59544b143 (.failContra10 2 2 7 0x196173cc284))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 6 2 (.triStar 5 1 (.triStar 7 1 (.triStar 6 1 (.triStar 8 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 23 0 8 0x59a5d03d138d (.erase10 2 2 13 23 3 8 0x5985d140f38d (.triStar 23 1 (.erase10 2 2 14 22 0 7 0x185d644f38d (.erase10 2 2 14 22 3 7 0x185d644f38d (.triStar 14 1 (.failExc10 3 0 5 0x1654d302 (.failContra10 3 1 6 0x5d438b1c4)))))))))))))))))),
    (.triStar 2 2 (.triStar 6 1 (.triStar 6 2 (.triStar 8 1 (.triStar 3 0 (.triStar 7 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 23 0 8 0x5996103ce357 (.erase10 2 2 13 23 3 8 0x6585d64503cd (.triStar 23 1 (.erase10 2 2 13 24 3 4 0x61758d (.erase10 2 2 13 26 3 6 0x44e61a5cd (.triStar 13 0 (.erase10 2 2 14 22 0 7 0x185d644f38d (.erase10 2 2 14 22 3 6 0x3ce65858d (.triStar 14 1 (.erase10 2 2 14 26 3 7 0x166903d138d (.erase10 2 2 15 22 3 4 0x58f38d (.erase10 2 2 15 26 1 5 0x1645a3ce (.erase10 2 2 15 26 3 4 0x6963cd (.triStar 15 0 (.failExc10 3 0 5 0x1654d302 (.failContra10 3 2 6 0x69140a204))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c17_g6_ok :
    ∃ ts, checkModelList modelsShard3_c17_g6 ts = true :=
  ⟨[
    (.triStar 7 1 (.failExc10 2 0 6 0x512289103 (.failContra10 2 1 6 0x54c207185)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c17` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c17_ok :
    ∃ ts, checkModelList modelsShard3_c17 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c17_g0_ok) certsShard3_c17_g1_ok) certsShard3_c17_g2_ok) certsShard3_c17_g3_ok) certsShard3_c17_g4_ok) certsShard3_c17_g5_ok) certsShard3_c17_g6_ok

private theorem certsShard3_c18_g0_ok :
    ∃ ts, checkModelList modelsShard3_c18_g0 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 8 0x49350f24d306 (.failContra10 2 1 6 0x5d638b1c3))))),
    (.triStar 5 0 (.triStar 6 2 (.triStar 7 1 (.triStar 4 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 7 0x1250f309346 (.failContra10 2 1 5 0x1758e2c3)))))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 5 0 (.triStar 6 1 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 9 0x1759a61044e34f)))))))),
    (.triStar 5 0 (.failExc10 2 0 9 0x1349550c24f346 (.failContra10 2 1 6 0x5d638b1c3)))
  ], by decide +kernel⟩

private theorem certsShard3_c18_g1_ok :
    ∃ ts, checkModelList modelsShard3_c18_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 2 (.triStar 7 1 (.failExc10 2 0 8 0x49350f24d306 (.failContra10 2 1 6 0x61638a1c5))))),
    (.triStar 3 2 (.triStar 6 1 (.triStar 3 1 (.failExc10 2 0 8 0x4944d124e307 (.failContra10 2 1 6 0x5d634a206))))),
    (.triStar 2 2 (.triStar 2 0 (.triStar 6 1 (.triStar 7 1 (.triStar 5 1 (.triStar 8 1 (.triStar 3 0 (.triStar 7 0 (.triStar 4 0 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 23 0 8 0x5986503ce357 (.erase10 2 2 13 23 3 9 0x185995d140f38d (.triStar 13 1 (.triStar 23 1 (.erase10 2 2 13 24 0 7 0x1a6103913cd (.erase10 2 2 13 24 3 4 0x61758d (.erase10 2 2 14 22 0 7 0x185d644f38d (.erase10 2 2 14 22 3 6 0x3ce65858d (.triStar 14 1 (.triStar 22 1 (.erase10 2 2 14 24 3 5 0x163d838d (.erase10 2 2 15 22 0 4 0x5cf58d (.erase10 2 2 15 22 3 4 0x58f38d (.erase10 2 2 16 24 0 4 0x61640f (.erase10 2 2 17 24 1 5 0x185913cd (.erase10 2 2 17 24 3 4 0x61140e (.triStar 24 0 (.failExc10 3 0 5 0x195d0382 (.failContra10 3 1 7 0x144d130b285))))))))))))))))))))))))))))),
    (.triStar 7 1 (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 8 0x49350f24d306 (.failContra10 2 1 6 0x5d638a1c5)))))
  ], by decide +kernel⟩

private theorem certsShard3_c18_g2_ok :
    ∃ ts, checkModelList modelsShard3_c18_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.triStar 8 1 (.triStar 5 1 (.triStar 7 1 (.triStar 5 0 (.triStar 5 2 (.triStar 7 0 (.triStar 8 0 (.triStar 4 0 (.failExc10 2 0 7 0x134942ca243 (.failContra10 2 2 9 0x195d859140e34f)))))))))))),
    (.triStar 4 1 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x59538c1c3 (.failContra10 2 2 7 0x19617450288))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 1 (.triStar 5 1 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 7 0x1349530a243 (.failContra10 2 2 9 0x185995d140f34e)))))))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 7 0x1348a30b243 (.failContra10 2 2 7 0x1661940f34e)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c18_g3_ok :
    ∃ ts, checkModelList modelsShard3_c18_g3 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 8 1 (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 3 0 (.failExc10 2 0 6 0x51230a243 (.failContra10 2 2 6 0x5983cd390)))))))),
    (.triStar 4 1 (.triStar 7 2 (.failExc10 3 0 6 0x69740e206 (.failContra10 3 2 6 0x59334c1c2)))),
    (.triStar 3 2 (.triStar 6 1 (.triStar 7 0 (.failExc10 2 1 6 0x59534a206 (.failContra10 2 2 7 0x196173cc2c5))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 8 1 (.triStar 6 1 (.triStar 7 1 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x51224b283 (.failContra10 2 2 6 0x65738d44f)))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c18_g4_ok :
    ∃ ts, checkModelList modelsShard3_c18_g4 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 1 (.triStar 8 1 (.triStar 6 1 (.triStar 7 1 (.triStar 6 2 (.triStar 3 0 (.failExc10 2 0 6 0x51228c243 (.failContra10 2 2 6 0x65738d44f))))))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 8 1 (.triStar 6 1 (.triStar 7 1 (.triStar 4 0 (.triStar 7 0 (.triStar 7 2 (.triStar 5 0 (.triStar 8 0 (.failExc10 2 0 7 0x144d22ca243 (.failContra10 2 2 9 0x195d661140f34e)))))))))))),
    (.triStar 3 2 (.triStar 6 0 (.failExc10 2 1 6 0x5d538a1c5 (.failContra10 2 2 6 0x65844b203)))),
    (.triStar 8 1 (.triStar 4 1 (.triStar 5 1 (.triStar 7 0 (.triStar 4 0 (.triStar 5 2 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 5 0x13490386 (.failContra10 2 1 5 0x165512c3))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c18_g5_ok :
    ∃ ts, checkModelList modelsShard3_c18_g5 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d240e206 (.failContra10 2 1 6 0x59544b103)))),
    (.triStar 6 1 (.triStar 4 0 (.triStar 6 2 (.failExc10 5 0 6 0x5d238c103 (.failContra10 5 1 7 0x1851940f282))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 3 0 (.triStar 7 0 (.triStar 3 1 (.triStar 4 2 (.triStar 7 2 (.triStar 5 2 (.triStar 6 2 (.failExc10 2 1 9 0x154944cd30b289 (.failContra10 2 2 7 0x185d940f388)))))))))))),
    (.triStar 5 0 (.triStar 8 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1651334b287))))
  ], by decide +kernel⟩

private theorem certsShard3_c18_g6_ok :
    ∃ ts, checkModelList modelsShard3_c18_g6 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1551330b287)))),
    (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1551330b287))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c18` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c18_ok :
    ∃ ts, checkModelList modelsShard3_c18 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c18_g0_ok) certsShard3_c18_g1_ok) certsShard3_c18_g2_ok) certsShard3_c18_g3_ok) certsShard3_c18_g4_ok) certsShard3_c18_g5_ok) certsShard3_c18_g6_ok

private theorem certsShard3_c19_g0_ok :
    ∃ ts, checkModelList modelsShard3_c19_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 2 (.triStar 4 1 (.failExc10 3 0 7 0x1949744e247 (.failContra10 3 1 6 0x61434b202))))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x164d534c287)))),
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x164d534c287)))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1551634c2c7))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g1_ok :
    ∃ ts, checkModelList modelsShard3_c19_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x144d534c287)))),
    (.triStar 3 0 (.triStar 7 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cb248 (.failContra10 2 1 6 0x5d638c1c6))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 9 0x1a65761140f388))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x59434b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g2_ok :
    ∃ ts, checkModelList modelsShard3_c19_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x59434b1c6)))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23c9206 (.failContra10 2 1 6 0x59530a1c3)))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 9 0x1865769140f388))),
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23c9206 (.failContra10 2 1 6 0x59538c1c5))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g3_ok :
    ∃ ts, checkModelList modelsShard3_c19_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4894ca143 (.failContra10 2 1 6 0x59434b1c6)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x59434b1c6)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 3 1 6 0x65544a184 (.failContra10 3 2 6 0x5933cc142)))),
    (.triStar 7 1 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x1449344e246 (.failContra10 2 2 6 0x69940f144)))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g4_ok :
    ∃ ts, checkModelList modelsShard3_c19_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x144d634b287)))),
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1655334c287)))),
    (.triStar 5 0 (.triStar 8 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x144d634b287)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1551334c287))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g5_ok :
    ∃ ts, checkModelList modelsShard3_c19_g5 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 2 1 (.triStar 4 1 (.triStar 7 1 (.triStar 5 2 (.triStar 8 2 (.failExc10 3 0 9 0x125535d130a24e (.failContra10 3 1 6 0x60d207102)))))))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 7 0x1a61744f388))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 5 0x1650d2c6))))))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 7 0x1961740f388))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g6_ok :
    ∃ ts, checkModelList modelsShard3_c19_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x1a61744f388))))),
    (.triStar 7 1 (.triStar 6 2 (.triStar 7 0 (.failExc10 2 0 6 0x4d23c9206 (.failContra10 2 1 7 0x1655430b283))))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 8 0x6985d03d1388))))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 7 0x1a61744f388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c19_g7_ok :
    ∃ ts, checkModelList modelsShard3_c19_g7 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 7 0x1869744f388))))),
    (.triStar 7 1 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d23c9206 (.failContra10 2 2 7 0x1961744d284))))),
    (.triStar 6 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 6 0x4894ca143 (.failContra10 2 2 5 0x194183c8))))))),
    (.triStar 4 2 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x1961740f388)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c19` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c19_ok :
    ∃ ts, checkModelList modelsShard3_c19 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c19_g0_ok) certsShard3_c19_g1_ok) certsShard3_c19_g2_ok) certsShard3_c19_g3_ok) certsShard3_c19_g4_ok) certsShard3_c19_g5_ok) certsShard3_c19_g6_ok) certsShard3_c19_g7_ok

end ClassicalSchur.TriangleRamseyFour62
