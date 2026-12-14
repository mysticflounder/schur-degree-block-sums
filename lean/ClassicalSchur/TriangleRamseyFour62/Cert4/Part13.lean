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
# Mode-1 refutation certificates, shard 4, part 13 (chunk 37, 27 models, 196 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c37_g0_ok :
    ∃ ts, checkModelList modelsShard4_c37_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 0 (.triStar 5 0 (.triStar 4 1 (.triStar 5 1 (.triStar 3 0 (.failExc10 2 2 6 0x61544a144 (.erase10 2 0 6 18 1 10 0x7596d748f2d0346 (.erase10 2 0 6 23 2 9 0xf40d7596d2197 (.erase10 2 0 11 18 1 9 0x1b65748f40d2c6 (.erase10 2 0 11 23 3 8 0x6d25cf40d2c6 (.erase10 2 0 13 23 1 7 0x125cf2d0346 (.erase10 2 0 13 23 3 6 0x5cf2c640d (.erase10 2 1 7 20 0 9 0x1c4da50920e307 (.erase10 2 1 7 22 0 7 0x839a5164c7 (.erase10 2 1 7 26 3 10 0x59471330920e687 (.erase10 2 1 7 28 3 8 0x20e59a4cc707 (.erase10 2 1 8 19 0 8 0x69c4c938c207 (.erase10 2 1 8 20 0 9 0x1651a70938c207 (.erase10 2 1 8 22 0 5 0x74d6508 (.erase10 2 1 8 22 2 7 0xe1da4d6508 (.erase10 2 1 9 20 0 5 0x13509207 (.erase10 2 1 9 20 2 7 0x13694389207 (.erase10 2 1 9 22 0 7 0x13696389207 (.failExc10 3 0 7 0x1a5d038d144 (.failContra10 3 1 7 0xb615248594)))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 8 0x61a49130e185 (.erase10 2 2 8 22 0 10 0x7155975102892c8 (.erase10 2 2 8 23 1 8 0x59528950b5c8 (.erase10 2 2 8 28 0 7 0x1c5102572c8 (.erase10 2 2 9 21 0 6 0x55424b5c8 (.erase10 2 2 9 22 3 8 0x71551640a209 (.erase10 2 2 9 28 3 8 0x2c9216715517 (.erase10 2 2 10 20 0 8 0x59524a2d7508 (.erase10 2 2 10 21 3 8 0x5175502ca248 (.erase10 2 2 10 22 1 6 0x59550a248 (.erase10 2 2 10 23 0 7 0x155092ca5c8 (.erase10 2 2 10 28 1 5 0x15710289 (.erase10 2 2 10 28 3 7 0x1c5102c9288 (.erase10 2 2 11 22 0 5 0x1558b289 (.erase10 2 2 16 22 1 5 0x15590289 (.erase10 2 2 16 22 3 6 0x58b24840a (.triStar 22 0 (.erase10 2 2 16 28 1 6 0x5dc2502ca (.failExc10 3 0 7 0x187133101c5 (.failContra10 3 1 7 0x1d5d244b182))))))))))))))))))))))))))),
    (.triStar 5 2 (.failExc10 2 0 6 0x75a44e103 (.failContra10 2 2 9 0x1c595510289205))),
    (.triStar 5 1 (.failExc10 2 0 6 0x69840c103 (.failContra10 2 1 9 0x1b5d3491247185)))
  ], by decide +kernel⟩

private theorem certsShard4_c37_g1_ok :
    ∃ ts, checkModelList modelsShard4_c37_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 9 0x1c65755138c283 (.failContra10 2 1 6 0x6983cd144))),
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 9 0x1c65755138c283 (.failContra10 2 1 7 0x1a6123cd1c4)))),
    (.failExc10 3 0 9 0x1755b68c2903c4 (.failContra10 3 2 9 0x194d420e258345)),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 9 0x157195ca44e303 (.failContra10 2 1 7 0x1a5183cd244))))
  ], by decide +kernel⟩

private theorem certsShard4_c37_g2_ok :
    ∃ ts, checkModelList modelsShard4_c37_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 9 0x1771954e44c283 (.failContra10 2 1 7 0x1a61234f1c4)))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 6 0 (.triStar 2 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 6 0x6983cd144 (.erase10 2 2 7 19 0 9 0x1b4d25892102c7 (.erase10 2 2 7 19 1 10 0x51b4d25892102c7 (.erase10 2 2 7 20 1 8 0x40b6d6513487 (.erase10 2 2 7 22 1 7 0x134902162c7 (.erase10 2 2 7 27 0 7 0x92db513487 (.erase10 2 2 8 18 0 8 0x4082d36d6487 (.erase10 2 2 8 18 1 8 0x51649024b207 (.erase10 2 2 8 19 0 6 0x2d64d2207 (.erase10 2 2 8 22 3 5 0x164d2207 (.erase10 2 2 8 27 3 5 0xb6d2207 (.erase10 2 2 9 18 0 4 0x489207 (.erase10 2 2 9 18 1 7 0x134902c9207 (.erase10 2 2 9 22 0 4 0x592248 (.erase10 2 2 9 22 3 5 0x16409207 (.erase10 2 2 11 27 3 6 0x6d02c9207 (.erase10 2 2 16 22 3 4 0x5902c9 (.failExc10 3 0 5 0x1b5902c2 (.failContra10 3 1 6 0x65738c144))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 6 2 (.triStar 4 1 (.failExc10 2 1 7 0x1a5583cd284 (.failContra10 2 2 7 0x1b59340b205))))),
    (.triStar 3 0 (.triStar 5 2 (.triStar 6 0 (.triStar 4 1 (.failExc10 2 1 7 0x195523ca1c4 (.failContra10 2 2 7 0x145dc2502c5))))))
  ], by decide +kernel⟩

private theorem certsShard4_c37_g3_ok :
    ∃ ts, checkModelList modelsShard4_c37_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 7 0x1c5d244c1c6 (.failContra10 2 2 7 0x1b59340b205))))),
    (.failExc10 3 1 9 0x1c4d25cb4481c2 (.failContra10 3 2 9 0x1569464938d285)),
    (.triStar 3 0 (.triStar 6 0 (.triStar 4 1 (.failExc10 2 1 8 0x49954d1cf284 (.failContra10 2 2 7 0x1c5d32d0205))))),
    (.triStar 4 1 (.triStar 3 0 (.failExc10 2 0 9 0x1971749138c1c6 (.failContra10 2 2 7 0x1b59340b205))))
  ], by decide +kernel⟩

private theorem certsShard4_c37_g4_ok :
    ∃ ts, checkModelList modelsShard4_c37_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 2 2 (.failExc10 4 0 7 0x195da44e343 (.failContra10 4 2 9 0x185546cf24c285)))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 6 0 (.triStar 3 2 (.failExc10 2 2 6 0x6d640b144 (.erase10 2 1 7 19 0 9 0x1569348d20f287 (.erase10 2 1 7 19 2 9 0x1569348d20f287 (.erase10 2 1 7 24 2 9 0x154d260f20d287 (.erase10 2 1 8 18 0 8 0x6954cf288487 (.erase10 2 1 8 18 2 9 0x1569848f34a207 (.erase10 2 1 8 19 0 9 0x1a61348a3cd207 (.erase10 2 1 8 26 2 5 0x1a1d3488 (.erase10 2 1 10 24 3 8 0x4d260f34a207 (.erase10 2 1 10 26 3 8 0x4d268d3ca207 (.erase10 2 1 13 26 3 6 0x68a2073cd (.erase10 2 1 15 24 3 6 0x60a2073cd (.failExc10 3 0 5 0x1a60f342 (.failContra10 3 2 6 0x71544a185)))))))))))))))))))),
    (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1c5d244c1c6 (.failContra10 2 1 7 0x1a6133cd203)))))),
    (.triStar 4 1 (.triStar 5 2 (.triStar 4 0 (.failExc10 2 1 7 0x1b65338c203 (.failContra10 2 2 6 0x5d444a185)))))
  ], by decide +kernel⟩

private theorem certsShard4_c37_g5_ok :
    ∃ ts, checkModelList modelsShard4_c37_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 0 (.triStar 3 1 (.failExc10 2 0 7 0x1649a44c1c6 (.failContra10 2 1 7 0x195533ca203))))),
    (.triStar 4 1 (.triStar 4 2 (.triStar 6 2 (.failExc10 2 1 8 0x55a4cc24e203 (.failContra10 2 2 6 0x6d444a185))))),
    (.failExc10 2 1 9 0x1a4d844b2121c5 (.failContra10 2 2 9 0x1b51754e24d284)),
    (.triStar 3 1 (.triStar 6 0 (.triStar 5 2 (.failExc10 2 0 7 0x197123911c6 (.failContra10 2 2 7 0x1459324b205)))))
  ], by decide +kernel⟩

private theorem certsShard4_c37_g6_ok :
    ∃ ts, checkModelList modelsShard4_c37_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 0 (.failExc10 3 0 9 0x186d669034f2c2 (.failContra10 3 1 7 0x1949738c1c5)))),
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1c5d244c1c6 (.failContra10 2 1 9 0x1a6154cf34a203)))),
    (.triStar 4 2 (.triStar 5 1 (.failExc10 3 0 7 0x184db3cc206 (.failContra10 3 1 9 0x1c5d44912c91c2))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c37` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c37_ok :
    ∃ ts, checkModelList modelsShard4_c37 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c37_g0_ok) certsShard4_c37_g1_ok) certsShard4_c37_g2_ok) certsShard4_c37_g3_ok) certsShard4_c37_g4_ok) certsShard4_c37_g5_ok) certsShard4_c37_g6_ok

end ClassicalSchur.TriangleRamseyFour62
