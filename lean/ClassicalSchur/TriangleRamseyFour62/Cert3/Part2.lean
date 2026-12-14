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
# Mode-1 refutation certificates, shard 3, part 2 (chunks 6 to 8, 70 models, 582 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c6_g0_ok :
    ∃ ts, checkModelList modelsShard3_c6_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 7 2 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1755434b286))))),
    (.triStar 4 0 (.triStar 2 1 (.triStar 5 2 (.failExc10 3 0 7 0x1a61544e306 (.failContra10 3 1 6 0x65434b1c2))))),
    (.triStar 2 1 (.triStar 5 2 (.triStar 7 1 (.failExc10 3 0 8 0x6925d130e206 (.failContra10 3 2 6 0x6d340f144))))),
    (.triStar 5 2 (.triStar 7 1 (.failExc10 3 1 6 0x695449184 (.failContra10 3 2 6 0x5933cc142))))
  ], by decide +kernel⟩

private theorem certsShard3_c6_g1_ok :
    ∃ ts, checkModelList modelsShard3_c6_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 7 0x1751634c286))))),
    (.triStar 4 0 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1655730d2c6))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 7 0x1551634c286))))),
    (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 7 0x155123cb207 (.failContra10 2 1 6 0x5d6309183))))
  ], by decide +kernel⟩

private theorem certsShard3_c6_g2_ok :
    ∃ ts, checkModelList modelsShard3_c6_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1551634c286))))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cb207 (.failContra10 2 1 6 0x5d638c185))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 4 0 (.failExc10 2 0 6 0x4884c9143 (.failContra10 2 1 8 0x30b3555d6506)))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 5 0 (.failExc10 2 0 6 0x4884c9143 (.failContra10 2 1 6 0x5d534c2c6))))))
  ], by decide +kernel⟩

private theorem certsShard3_c6_g3_ok :
    ∃ ts, checkModelList modelsShard3_c6_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 7 0x1655734c2c6))))),
    (.triStar 3 0 (.triStar 7 1 (.triStar 5 2 (.triStar 4 0 (.triStar 2 1 (.triStar 2 2 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.triStar 7 2 (.failExc10 2 0 7 0x155123cb207 (.erase10 2 2 16 26 0 7 0x1969140d103 (.erase10 2 2 17 27 0 7 0x196d140d103 (.failExc10 3 2 6 0x5d43cc142 (.erase10 3 0 8 21 1 9 0x1961255038d2c8 (.erase10 3 0 8 24 1 9 0x126d854d40e2c8 (.erase10 3 0 8 24 2 7 0x1261540e2c8 (.erase10 3 0 8 25 1 8 0x4996102ce348 (.erase10 3 0 8 27 2 7 0x1855b3502c8 (.erase10 3 0 11 18 1 8 0x34e6d85522c8 (.erase10 3 0 11 25 2 5 0x123592c8 (.erase10 3 0 11 25 3 5 0x195522c8 (.erase10 3 0 11 27 3 5 0x1b5522c8 (.erase10 3 0 13 27 3 6 0x6ce40d2c8 (.erase10 2 2 13 26 1 5 0x1a41b44d (.erase10 2 2 16 25 1 5 0x1a419343 (.failContra10 3 0 4 0x65034b)))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 5 2 (.triStar 7 1 (.triStar 4 2 (.triStar 6 2 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 2 6 0x6da40f144 (.erase10 2 0 8 19 1 8 0x51254e44a213 (.erase10 2 0 8 19 3 9 0x144954ce311288 (.triStar 8 2 (.triStar 19 2 (.erase10 2 0 8 20 1 7 0x1651138a308 (.erase10 2 0 8 20 3 7 0x144ce311288 (.erase10 2 0 10 18 1 8 0x51238c4d1288 (.erase10 2 0 10 18 3 7 0xc3944d2288 (.triStar 18 2 (.erase10 2 0 14 18 1 4 0x4ce488 (.erase10 2 0 14 18 3 4 0x48e288 (.failExc10 3 0 5 0xb512388 (.failContra10 3 1 5 0x154d1282)))))))))))))))))))))),
    (.triStar 4 1 (.triStar 7 0 (.triStar 5 2 (.triStar 2 0 (.triStar 3 2 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 2 9 0x196986d140f387 (.erase10 2 0 8 19 1 7 0x144ca248103 (.failExc10 4 2 6 0x612388143 (.erase10 4 1 9 19 2 8 0x5975102ca253 (.erase10 2 0 8 19 3 4 0x4c9203 (.triStar 19 2 (.erase10 2 0 10 20 3 6 0x50a248103 (.failContra10 4 1 8 0x31a5cb513289)))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c6_g4_ok :
    ∃ ts, checkModelList modelsShard3_c6_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d23c81c5 (.failContra10 2 2 8 0x698651409344))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x5d534b185 (.failContra10 2 2 4 0x6503c7))))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x5d534b185 (.failContra10 2 2 7 0x1961a40f387)))),
    (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x5d634b185 (.failContra10 2 2 8 0x65868e4503c7))))
  ], by decide +kernel⟩

private theorem certsShard3_c6_g5_ok :
    ∃ ts, checkModelList modelsShard3_c6_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23c81c5 (.failContra10 2 1 7 0x1755838a246))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 2 1 (.triStar 5 1 (.triStar 6 2 (.triStar 4 2 (.triStar 7 2 (.failExc10 3 0 9 0x184d749038d2c8 (.failContra10 3 1 6 0x511185102))))))))),
    (.failExc10 2 0 9 0x145524d138c205 (.failContra10 2 1 9 0x1865758a34b247)),
    (.triStar 3 1 (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1551734b286)))))
  ], by decide +kernel⟩

private theorem certsShard3_c6_g6_ok :
    ∃ ts, checkModelList modelsShard3_c6_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 7 0x1655434c286)))),
    (.triStar 4 1 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 9 0x1759550d30b286))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 7 0x1655434c286))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 5 1 (.triStar 2 1 (.triStar 7 0 (.failExc10 2 2 7 0x19698251344 (.erase10 2 0 8 19 1 7 0x144cf2881c6 (.erase10 2 0 10 18 1 7 0x1448f2881c6 (.failExc10 3 0 7 0x154d238c20a (.failContra10 3 1 6 0x60d1c6102)))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c6` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c6_ok :
    ∃ ts, checkModelList modelsShard3_c6 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c6_g0_ok) certsShard3_c6_g1_ok) certsShard3_c6_g2_ok) certsShard3_c6_g3_ok) certsShard3_c6_g4_ok) certsShard3_c6_g5_ok) certsShard3_c6_g6_ok

private theorem certsShard3_c7_g0_ok :
    ∃ ts, checkModelList modelsShard3_c7_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 5 1 (.triStar 2 1 (.triStar 7 0 (.failExc10 2 2 6 0x65a449344 (.erase10 2 0 8 19 1 7 0x124cf2881c6 (.failExc10 3 0 7 0x1551338c20a (.failContra10 3 1 6 0x68d1c6102)))))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 5 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 2 7 0x18651409344 (.erase10 2 0 8 18 1 7 0x1348f2881c6 (.erase10 2 0 8 18 2 6 0x4d23c8506 (.erase10 2 0 8 19 3 4 0x4d2207 (.erase10 2 0 10 19 2 6 0x4cf2881c6 (.failExc10 3 0 4 0x4cc288 (.failContra10 3 1 6 0x64d1c6102))))))))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 7 0 (.triStar 7 2 (.failExc10 2 0 6 0x4884c9143 (.failContra10 2 1 6 0x2d4595346)))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 6 0x4884c9143 (.failContra10 2 1 7 0x1551628d2c6))))))
  ], by decide +kernel⟩

private theorem certsShard3_c7_g1_ok :
    ∃ ts, checkModelList modelsShard3_c7_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 7 0x1455728d2c6))))),
    (.failExc10 3 0 9 0x1b65849038d206 (.failContra10 3 1 9 0x155d368944b284)),
    (.triStar 7 1 (.triStar 7 0 (.failExc10 2 1 6 0x60d5c9183 (.failContra10 2 2 6 0x6da40f144)))),
    (.triStar 7 1 (.triStar 7 0 (.failExc10 2 1 6 0x617349183 (.failContra10 2 2 6 0x6da40f144))))
  ], by decide +kernel⟩

private theorem certsShard3_c7_g2_ok :
    ∃ ts, checkModelList modelsShard3_c7_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 2 1 (.failExc10 3 0 6 0x64f1c6142 (.failContra10 3 2 7 0x174da40d244)))),
    (.triStar 4 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 0 (.triStar 7 0 (.triStar 6 2 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 2 8 0x61969140f387 (.erase10 2 1 11 22 3 5 0x1758d2c5 (.erase10 2 1 12 22 0 6 0x58d30b185 (.failExc10 3 0 6 0x68f1c6142 (.failContra10 3 1 6 0x58e30b288))))))))))))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 0 (.triStar 7 0 (.triStar 2 0 (.triStar 6 2 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 2 7 0x1869140e3c7 (.erase10 2 0 9 19 3 4 0x513243 (.erase10 2 0 10 19 2 6 0x4c9288103 (.erase10 2 1 11 23 3 5 0x1754d2c5 (.triStar 23 2 (.failExc10 3 0 6 0x68f1c6142 (.failContra10 3 1 7 0x1358e3082ca))))))))))))))))),
    (.triStar 3 2 (.triStar 7 1 (.triStar 7 2 (.triStar 2 0 (.failExc10 4 0 7 0x1b5573cd2c2 (.failContra10 4 1 7 0x1a51340a246))))))
  ], by decide +kernel⟩

private theorem certsShard3_c7_g3_ok :
    ∃ ts, checkModelList modelsShard3_c7_g3 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 1 (.triStar 3 2 (.triStar 4 0 (.triStar 2 1 (.triStar 5 0 (.triStar 6 2 (.triStar 7 1 (.triStar 4 2 (.triStar 7 2 (.triStar 2 0 (.failExc10 2 2 7 0x1869140e3c7 (.erase10 2 0 8 18 2 6 0x512248283 (.erase10 2 0 9 18 3 6 0x48a248103 (.triStar 18 2 (.erase10 2 1 11 22 3 6 0x5d654b185 (.erase10 2 1 12 21 2 5 0x1654c2c5 (.erase10 2 1 13 21 3 6 0x54d30b185 (.triStar 21 2 (.failExc10 3 1 6 0x4cd2481c6 (.failContra10 3 2 5 0x143d72c4))))))))))))))))))))),
    (.triStar 6 0 (.triStar 5 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23c81c5 (.failContra10 2 1 7 0x1551630b283))))),
    (.triStar 7 0 (.triStar 5 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23c81c5 (.failContra10 2 1 8 0x59454a38c2c3)))))),
    (.triStar 4 0 (.triStar 6 0 (.triStar 7 0 (.triStar 7 2 (.triStar 6 1 (.failExc10 2 0 6 0x4884cf1c5 (.failContra10 2 1 6 0x54e50a2c3)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c7_g4_ok :
    ∃ ts, checkModelList modelsShard3_c7_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 4 0 6 0x55b44f2c2 (.failContra10 4 2 6 0x6943891c5))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 4 0 7 0x1955b44f2c2 (.failContra10 4 2 6 0x6133891c5))))),
    (.triStar 7 1 (.triStar 3 2 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.triStar 2 0 (.triStar 5 1 (.failExc10 2 2 5 0x19691387 (.erase10 2 0 8 18 3 6 0x48a248103 (.triStar 18 1 (.failExc10 3 0 5 0x1b650382 (.failContra10 3 2 4 0x4ca207))))))))))))),
    (.triStar 2 1 (.triStar 4 0 (.triStar 6 1 (.triStar 2 2 (.triStar 3 2 (.triStar 5 0 (.triStar 7 0 (.triStar 3 1 (.triStar 6 0 (.triStar 4 2 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d23c81c5 (.erase10 2 1 9 21 0 8 0x5945cb28c255 (.erase10 2 1 9 21 2 9 0x1859454b38c289 (.erase10 2 1 9 22 2 8 0x51654e2cc289 (.erase10 2 1 10 20 2 8 0x5ce316554289 (.erase10 2 1 11 22 3 6 0x51638b289 (.failExc10 3 0 9 0x196d848d40e206 (.failExc10 4 2 6 0x6143891c5 (.erase10 4 0 8 19 3 9 0x1749a4cd44f2c8 (.erase10 4 0 8 23 3 7 0x112da4d2217 (.erase10 4 0 8 26 2 8 0x49368d2d13c8 (.erase10 4 0 8 26 3 6 0x3da48b5c8 (.erase10 4 0 11 18 3 6 0x49a3d12c8 (.erase10 4 0 11 19 1 5 0x174d22c8 (.erase10 4 0 11 19 3 4 0x4d22c8 (.triStar 19 2 (.erase10 2 1 11 22 0 5 0x162542ca (.triStar 22 2 (.failContra10 3 1 6 0x69750b144)))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c7_g5_ok :
    ∃ ts, checkModelList modelsShard3_c7_g5 ts = true :=
  ⟨[
    (.triStar 7 0 (.failExc10 2 0 9 0x1551349138c205 (.failContra10 2 1 6 0x5d6349183))),
    (.triStar 5 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1449344e205 (.failContra10 2 1 6 0x5d6349183))))),
    (.triStar 4 1 (.triStar 5 2 (.triStar 6 1 (.triStar 7 2 (.failExc10 3 0 7 0x1569644b3c2 (.failContra10 3 2 6 0x6d23891c5))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c7` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c7_ok :
    ∃ ts, checkModelList modelsShard3_c7 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c7_g0_ok) certsShard3_c7_g1_ok) certsShard3_c7_g2_ok) certsShard3_c7_g3_ok) certsShard3_c7_g4_ok) certsShard3_c7_g5_ok

private theorem certsShard3_c8_g0_ok :
    ∃ ts, checkModelList modelsShard3_c8_g0 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 3 0 7 0x1955b44f342 (.failContra10 3 2 6 0x6123891c5))))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 6 0x4d23c81c5 (.failContra10 2 1 7 0x1759438b244))))),
    (.triStar 7 1 (.failExc10 2 0 9 0x145524d138c205 (.failContra10 2 2 6 0x6da40f103))),
    (.triStar 4 2 (.failExc10 2 0 9 0x1551349038d206 (.failContra10 2 1 6 0x61744a143)))
  ], by decide +kernel⟩

private theorem certsShard3_c8_g1_ok :
    ∃ ts, checkModelList modelsShard3_c8_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 9 0x1551349038d206 (.failContra10 2 1 6 0x5ca611143))),
    (.triStar 7 1 (.triStar 6 2 (.triStar 2 0 (.failExc10 3 0 6 0x6553cb182 (.failContra10 3 1 7 0x1651230a205))))),
    (.triStar 7 1 (.triStar 6 2 (.triStar 2 0 (.failExc10 3 0 6 0x6553cb182 (.failContra10 3 1 7 0x1651230a205))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x5d530b185 (.failContra10 2 2 7 0x196d844f387)))))
  ], by decide +kernel⟩

private theorem certsShard3_c8_g2_ok :
    ∃ ts, checkModelList modelsShard3_c8_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 5 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 2 6 0x69944f387 (.erase10 2 0 8 18 1 5 0x12253203 (.erase10 2 0 8 20 3 5 0x144c9203 (.triStar 8 1 (.erase10 2 0 9 18 3 4 0x489204 (.failExc10 4 2 4 0x50b247 (.erase10 4 0 13 25 3 6 0x6513cd142 (.triStar 25 1 (.erase10 4 0 13 27 2 6 0x6d164f345 (.erase10 4 0 17 27 3 4 0x6d1345 (.triStar 27 1 (.failExc10 5 0 6 0x50e2ca184 (.failContra10 5 2 4 0x491309))))))))))))))))))))))))),
    (.triStar 7 0 (.triStar 4 2 (.triStar 6 2 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 2 7 0x1961140f387 (.erase10 2 0 8 18 3 5 0x13489203 (.erase10 2 0 8 20 1 7 0x1448a248103 (.erase10 2 1 11 22 3 5 0x1654d2c5 (.triStar 22 0 (.failExc10 3 1 6 0x4912c9144 (.failContra10 3 2 6 0x50c4ca207)))))))))))))))),
    (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 3 1 (.triStar 4 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 2 4 0x6503c7 (.erase10 2 0 8 18 1 7 0x1250a248103 (.erase10 2 1 11 22 0 6 0x5d630b346 (.erase10 2 1 11 23 2 5 0x1758d2c5 (.erase10 2 1 11 23 3 4 0x5cd2c6 (.triStar 23 0 (.erase10 2 1 12 22 3 6 0x58d30b185 (.triStar 22 0 (.failExc10 3 2 6 0x48f30a207 (.erase10 3 0 13 25 3 5 0x19590342 (.triStar 25 1 (.failExc10 4 0 6 0x6d13cd142 (.failContra10 4 2 5 0x1438b207))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.triStar 5 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 2 7 0x1a65840f387 (.erase10 2 1 12 21 2 7 0x1754d30b185 (.failExc10 3 2 7 0x1651230a207 (.erase10 3 0 14 23 2 7 0x1a5d038d182 (.failExc10 4 2 7 0x154932c9207 (.erase10 4 1 16 22 2 7 0x1459030a183 (.failExc10 6 2 7 0x1755434b287 (.erase10 6 0 17 18 2 7 0x16491308143 (.failExc10 7 0 5 0x1749138a (.failContra10 7 1 5 0x1559024c))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c8_g3_ok :
    ∃ ts, checkModelList modelsShard3_c8_g3 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 7 1 (.triStar 3 2 (.triStar 4 2 (.triStar 6 2 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 2 5 0x19691387 (.erase10 2 0 8 18 3 5 0x13252203 (.triStar 18 1 (.erase10 2 0 9 19 3 4 0x4c9204 (.erase10 2 0 10 20 2 5 0x144ca243 (.erase10 2 0 10 20 3 4 0x50a203 (.triStar 10 1 (.failExc10 4 2 4 0x512247 (.erase10 4 1 10 21 3 6 0x6d54ca183 (.erase10 4 1 12 19 0 5 0x154cc283 (.erase10 4 1 16 19 3 6 0x4d030a183 (.triStar 19 0 (.failExc10 5 1 6 0x6103c80c2 (.failContra10 5 2 5 0x1430d247))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 6 0 (.triStar 7 2 (.failExc10 3 1 6 0x51244a245 (.failContra10 3 2 6 0x6d73081c4))))),
    (.triStar 7 0 (.triStar 3 0 (.triStar 6 0 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 5 0x1758d305 (.failContra10 2 2 6 0x65844f407))))))),
    (.triStar 2 0 (.triStar 6 0 (.triStar 7 2 (.failExc10 3 1 7 0x1b51344a245 (.failContra10 3 2 6 0x5923081c4)))))
  ], by decide +kernel⟩

private theorem certsShard3_c8_g4_ok :
    ∃ ts, checkModelList modelsShard3_c8_g4 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 7 0 (.triStar 7 2 (.triStar 5 1 (.failExc10 3 0 7 0x1849b40d206 (.failContra10 3 1 7 0x1a4d944b285)))))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 4 2 (.triStar 7 0 (.triStar 7 2 (.triStar 5 1 (.failExc10 3 0 6 0x58d690206 (.failContra10 3 1 6 0x44a55b505)))))))),
    (.triStar 5 2 (.triStar 6 1 (.triStar 7 0 (.triStar 6 2 (.triStar 3 1 (.triStar 4 2 (.triStar 7 2 (.triStar 6 0 (.failExc10 2 1 6 0x617349183 (.erase10 2 0 8 19 3 9 0x125154cc44e2c8 (.erase10 2 0 8 20 3 8 0x4954cb44e508 (.erase10 2 0 8 21 2 8 0x49454c2d1388 (.erase10 2 0 11 18 3 7 0x1551230e2c8 (.erase10 2 0 12 18 2 7 0x154d244c2c8 (.erase10 2 0 14 18 3 7 0x1349130e2c8 (.failExc10 3 0 5 0x1448e206 (.failContra10 3 2 6 0x5d63091c4)))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c8` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c8_ok :
    ∃ ts, checkModelList modelsShard3_c8 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c8_g0_ok) certsShard3_c8_g1_ok) certsShard3_c8_g2_ok) certsShard3_c8_g3_ok) certsShard3_c8_g4_ok

end ClassicalSchur.TriangleRamseyFour62
