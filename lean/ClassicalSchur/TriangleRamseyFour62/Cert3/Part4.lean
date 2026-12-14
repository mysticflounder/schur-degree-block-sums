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
# Mode-1 refutation certificates, shard 3, part 4 (chunks 11 to 12, 59 models, 392 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c11_g0_ok :
    ∃ ts, checkModelList modelsShard3_c11_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 2 (.triStar 4 1 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 0 5 0x13490385 (.failContra10 2 2 5 0x1b68f2c6))))))),
    (.triStar 5 1 (.triStar 2 1 (.triStar 5 2 (.triStar 6 1 (.triStar 4 2 (.triStar 7 2 (.failExc10 3 0 9 0x1a59754d44f308 (.failContra10 3 1 6 0x6d340b182)))))))),
    (.triStar 5 1 (.triStar 5 2 (.failExc10 3 1 6 0x65340b182 (.failContra10 3 2 6 0x69538a1c4)))),
    (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 6 0 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 8 0x4d250d40e205 (.failContra10 2 1 8 0x6165cc44b284))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c11_g1_ok :
    ∃ ts, checkModelList modelsShard3_c11_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x154d240e205 (.failContra10 2 1 9 0x1961759130b284)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x154c84523c4 (.failContra10 2 2 6 0x68e64a1c3))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x144d244f204 (.failContra10 2 2 6 0x69938a1c3))))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1551630b286)))))
  ], by decide +kernel⟩

private theorem certsShard3_c11_g2_ok :
    ∃ ts, checkModelList modelsShard3_c11_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1458a34c2c6))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 7 0x155123cc207 (.failContra10 2 1 8 0x59960d24e285))))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 3 0 6 0x69444f185 (.failContra10 3 2 6 0x593389102)))),
    (.triStar 2 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 4 2 (.triStar 6 2 (.triStar 7 0 (.triStar 5 0 (.failExc10 2 2 6 0x6da450103 (.erase10 2 1 9 21 0 10 0x5585d664d30a24e (.erase10 2 1 9 22 0 9 0x1561758e34c289 (.erase10 2 1 9 22 2 9 0x155d958c38d289 (.erase10 2 1 9 23 0 9 0x1561758e34c289 (.erase10 2 1 9 23 2 8 0x55758e30d289 (.erase10 2 1 9 24 0 4 0x616549 (.erase10 2 1 9 24 2 7 0x1859738d289 (.erase10 2 1 9 25 0 7 0x155d930e289 (.erase10 2 1 10 21 0 8 0x55958c38d289 (.erase10 2 1 10 21 2 8 0x38c6165d5289 (.erase10 2 1 10 22 3 5 0x17595289 (.erase10 2 1 10 24 0 5 0x15318289 (.erase10 2 1 10 24 3 5 0xe615289 (.triStar 10 2 (.erase10 2 1 10 25 3 5 0x195d5289 (.erase10 2 1 12 21 2 6 0x5ce54c289 (.erase10 2 1 12 25 3 6 0x64d38c289 (.erase10 2 1 13 21 0 6 0x54e34c289 (.erase10 2 1 13 21 2 4 0x54d289 (.erase10 2 1 13 25 2 4 0x65534a (.erase10 2 1 13 25 3 4 0x64d309 (.triStar 25 0 (.erase10 2 1 14 21 0 4 0x54e34a (.erase10 2 1 14 22 2 5 0x1654e289 (.erase10 2 1 14 22 3 4 0x58e289 (.triStar 14 0 (.failExc10 3 1 6 0x60b44c244 (.failContra10 3 2 5 0x1650f342)))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c11_g3_ok :
    ∃ ts, checkModelList modelsShard3_c11_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 2 2 (.triStar 5 0 (.triStar 6 2 (.triStar 4 1 (.triStar 2 0 (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 2 7 0x1961140f387 (.erase10 2 0 8 18 1 7 0x1448a248103 (.erase10 2 0 8 18 3 4 0x512203 (.triStar 8 2 (.failExc10 3 0 6 0x69840e185 (.failContra10 3 1 7 0x1549130b24a))))))))))))))),
    (.triStar 2 2 (.triStar 5 0 (.failExc10 3 0 6 0x69840e185 (.failContra10 3 2 6 0x5d23481c4)))),
    (.triStar 3 1 (.triStar 7 1 (.triStar 2 2 (.triStar 6 2 (.triStar 4 2 (.triStar 6 0 (.triStar 7 2 (.triStar 3 0 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 1 7 0x1859738d304 (.failExc10 3 2 6 0x5943cd102 (.erase10 3 1 9 19 2 8 0x5da4ca44c2c9 (.erase10 3 1 9 19 3 9 0x176994d130b24a (.erase10 3 1 9 25 2 7 0x174d930b289 (.erase10 3 1 9 25 3 8 0x55a64c44b4c9 (.triStar 9 0 (.erase10 2 2 10 26 3 5 0x1a651283 (.triStar 26 0 (.failContra10 3 1 8 0x55364c44b289)))))))))))))))))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 6 0 (.triStar 7 2 (.triStar 6 1 (.triStar 3 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 1 6 0x5d838d304 (.erase10 2 0 8 18 2 6 0x4d23c8505 (.failExc10 3 0 5 0x1a490205 (.failContra10 3 1 7 0x1955124c2ca)))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c11_g4_ok :
    ∃ ts, checkModelList modelsShard3_c11_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 2 (.triStar 6 1 (.triStar 5 0 (.triStar 7 0 (.failExc10 2 1 8 0x5955c938d304 (.failContra10 2 2 5 0x1a651403))))))),
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d23c81c4 (.failContra10 2 2 6 0x69944a183)))),
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4884cf1c4 (.failContra10 2 2 6 0x69944a183)))),
    (.triStar 5 0 (.failExc10 2 1 9 0x155d660938d2c4 (.failContra10 2 2 6 0x69944a183)))
  ], by decide +kernel⟩

private theorem certsShard3_c11_g5_ok :
    ∃ ts, checkModelList modelsShard3_c11_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 1 9 0x1761654a44c2c4 (.failContra10 2 2 6 0x6d93491c3))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4914cf184 (.failContra10 2 1 9 0x185d655034c2c5))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d244f184 (.failContra10 2 1 9 0x185d655034c2c5))),
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 8 0x49550e350206 (.failContra10 2 1 9 0x1961759130b284))))
  ], by decide +kernel⟩

private theorem certsShard3_c11_g6_ok :
    ∃ ts, checkModelList modelsShard3_c11_g6 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 4 0 (.triStar 3 2 (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x51240e184 (.failContra10 2 1 8 0x65858c2912cd))))))),
    (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 6 0x4d240e184 (.failContra10 2 2 6 0x6da3c91c5)))),
    (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 2 6 0x6d944f1c6))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c11` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c11_ok :
    ∃ ts, checkModelList modelsShard3_c11 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c11_g0_ok) certsShard3_c11_g1_ok) certsShard3_c11_g2_ok) certsShard3_c11_g3_ok) certsShard3_c11_g4_ok) certsShard3_c11_g5_ok) certsShard3_c11_g6_ok

private theorem certsShard3_c12_g0_ok :
    ∃ ts, checkModelList modelsShard3_c12_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 2 (.triStar 5 0 (.triStar 4 2 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 7 0x1755430d2ce)))))))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 5 0 (.triStar 4 2 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 7 0x1755434e30b)))))))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 2 6 0x6d944f1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 2 6 0x6d944f1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g1_ok :
    ∃ ts, checkModelList modelsShard3_c12_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 0 (.triStar 4 2 (.triStar 3 0 (.triStar 5 0 (.triStar 5 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 9 0x185d458a38d30b))))))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 0 (.triStar 4 2 (.triStar 3 0 (.triStar 5 0 (.triStar 5 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 9 0x185d458a34c2ce))))))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 3 0 (.triStar 5 0 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 9 0x1759854a38d30b)))))))),
    (.triStar 4 0 (.triStar 6 2 (.triStar 3 0 (.failExc10 2 1 7 0x1859538c2c5 (.failContra10 2 2 6 0x6d944f1c6)))))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g2_ok :
    ∃ ts, checkModelList modelsShard3_c12_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 2 (.triStar 3 0 (.failExc10 2 1 8 0x5955cd38c2c5 (.failContra10 2 2 6 0x6d944f1c6))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 6 2 (.triStar 3 0 (.failExc10 2 1 6 0x59538c2c5 (.failContra10 2 2 6 0x6d944f1c6)))))),
    (.triStar 5 0 (.triStar 6 1 (.triStar 4 0 (.triStar 3 1 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x1754e3162c5 (.failContra10 2 2 4 0x691407)))))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 7 2 (.failExc10 2 1 8 0x55758d30b385 (.failContra10 2 2 6 0x68f6d11c6)))))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g3_ok :
    ∃ ts, checkModelList modelsShard3_c12_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x1859538c2c5 (.failContra10 2 2 6 0x6d944f1c6))))),
    (.triStar 4 0 (.failExc10 2 1 9 0x1761654d38c2c5 (.failContra10 2 2 6 0x6d944f1c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x512288103 (.failContra10 2 1 9 0x185d654e34c2c5))),
    (.triStar 5 1 (.failExc10 2 0 6 0x513288103 (.failContra10 2 1 9 0x185d654e34c2c5)))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g4_ok :
    ∃ ts, checkModelList modelsShard3_c12_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x1349534b207 (.failContra10 2 1 9 0x1961758e30a246)))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 6 0x553289203 (.failContra10 2 2 4 0x6503c6))))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 7 0x144d2289203 (.failContra10 2 2 6 0x6d944f1c6))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 7 2 (.failExc10 2 1 7 0x1754c396345 (.failContra10 2 2 6 0x6d164f1c6)))))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g5_ok :
    ∃ ts, checkModelList modelsShard3_c12_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x156162ce305 (.failContra10 2 2 6 0x6d944f1c6)))),
    (.triStar 7 2 (.failExc10 2 0 9 0x1551348b289203 (.failContra10 2 1 6 0x60d5ce144))),
    (.triStar 7 2 (.failExc10 2 0 9 0x1551348b289203 (.failContra10 2 1 6 0x61738d144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1551348b289203 (.failContra10 2 1 6 0x61738d144)))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g6_ok :
    ∃ ts, checkModelList modelsShard3_c12_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.triStar 6 2 (.triStar 5 1 (.triStar 3 2 (.triStar 7 2 (.failExc10 2 0 10 0x5944d254e3513c8 (.failContra10 2 2 6 0x6da2891c6)))))))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 7 0x134942ca248 (.failContra10 2 2 9 0x1961759140f38d)))))))))))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 3 0 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 1 7 0x124cc2ca248 (.failContra10 2 2 8 0x5d665140e34f)))))))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 3 0 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 1 7 0x124c930b288 (.failContra10 2 2 8 0x5d664f44e350))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c12_g7_ok :
    ∃ ts, checkModelList modelsShard3_c12_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 4 1 (.triStar 6 1 (.triStar 6 2 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 1 7 0x1549430b248 (.failContra10 2 2 9 0x175996113ce350)))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 7 0x1250930b288 (.failContra10 2 2 7 0x175983ce350))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 2 (.triStar 8 1 (.failExc10 2 1 6 0x49430b288 (.failContra10 2 2 8 0x61958e45034f)))))))),
    (.triStar 5 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c12` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c12_ok :
    ∃ ts, checkModelList modelsShard3_c12 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c12_g0_ok) certsShard3_c12_g1_ok) certsShard3_c12_g2_ok) certsShard3_c12_g3_ok) certsShard3_c12_g4_ok) certsShard3_c12_g5_ok) certsShard3_c12_g6_ok) certsShard3_c12_g7_ok

end ClassicalSchur.TriangleRamseyFour62
