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
# Mode-1 refutation certificates, shard 3, part 3 (chunks 9 to 10, 57 models, 381 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c9_g0_ok :
    ∃ ts, checkModelList modelsShard3_c9_g0 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 2 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 6 2 (.failExc10 2 0 8 0x55350e44c20b (.failContra10 2 1 6 0x5c960d183)))))))),
    (.triStar 6 0 (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.triStar 4 0 (.failExc10 2 0 6 0x512288103 (.failContra10 2 2 7 0x196913903c7))))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x513288103 (.failContra10 2 2 4 0x6993c7))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x513288103 (.failContra10 2 2 7 0x196d844f387)))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g1_ok :
    ∃ ts, checkModelList modelsShard3_c9_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 2 (.triStar 5 2 (.triStar 7 1 (.triStar 4 2 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 2 6 0x6da40f103 (.erase10 2 0 8 19 3 8 0x59250e30b213 (.erase10 2 0 8 21 1 8 0x5544d130e2c8 (.erase10 2 0 11 18 3 8 0x59349138c20b (.erase10 2 0 12 18 3 7 0x1349138c2c8 (.erase10 2 0 17 18 1 7 0x144d244c2c8 (.failExc10 3 0 7 0x1949544d205 (.failContra10 3 2 6 0x5d32c91c2))))))))))))))),
    (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 7 0x1551340d206 (.failContra10 2 2 6 0x6d93091c4))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 6 0x51240d206 (.failContra10 2 2 6 0x6cc6491c4)))))),
    (.triStar 7 1 (.triStar 5 2 (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 8 0x51348d40e206 (.failContra10 2 2 6 0x6da3091c4))))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g2_ok :
    ∃ ts, checkModelList modelsShard3_c9_g2 ts = true :=
  ⟨[
    (.triStar 5 2 (.failExc10 2 0 9 0x1551348b289203 (.failContra10 2 1 6 0x5d634c184))),
    (.triStar 6 1 (.triStar 5 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 8 0x4d25492ca203 (.failContra10 2 1 6 0x58c5cd184)))))),
    (.triStar 6 1 (.triStar 5 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 8 0x20a253554483 (.failContra10 2 1 6 0x5d634c184)))))),
    (.triStar 5 2 (.triStar 5 1 (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x553289203 (.failContra10 2 1 6 0x5cc58d184))))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g3_ok :
    ∃ ts, checkModelList modelsShard3_c9_g3 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 5 1 (.triStar 4 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x51220a243 (.failContra10 2 1 6 0x5d634c184))))))),
    (.triStar 5 2 (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x144d2289203 (.failContra10 2 1 6 0x5d634c184))))),
    (.triStar 5 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d23c81c4 (.failContra10 2 1 7 0x1651738b245))))),
    (.triStar 3 1 (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 6 0x55340d206 (.failContra10 2 2 6 0x64c6c91c3))))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g4_ok :
    ∃ ts, checkModelList modelsShard3_c9_g4 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 7 0x144d540d206 (.failContra10 2 2 6 0x6da3091c3))))),
    (.triStar 6 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 4 0x5133c5 (.failContra10 2 2 6 0x69938a1c4))))),
    (.triStar 6 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1351244f345 (.failContra10 2 2 6 0x6d938a1c4))))),
    (.triStar 6 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 6 0x3544d23c5 (.failContra10 2 2 6 0x69938a1c4)))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g5_ok :
    ∃ ts, checkModelList modelsShard3_c9_g5 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 0 (.triStar 7 2 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 7 0x1655430b286))))),
    (.triStar 7 0 (.failExc10 2 0 9 0x1551348f30a207 (.failContra10 2 1 6 0x616389183))),
    (.triStar 7 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 7 0x154cc28f207 (.failContra10 2 1 6 0x616389183)))))),
    (.triStar 3 2 (.triStar 7 1 (.triStar 2 0 (.failExc10 4 0 7 0x1a59740d302 (.failContra10 4 1 7 0x1b4d2449205)))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g6_ok :
    ∃ ts, checkModelList modelsShard3_c9_g6 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x512248103 (.failContra10 2 2 9 0x186d968e4503c7))),
    (.triStar 5 0 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 7 0x155123cc207 (.failContra10 2 1 6 0x5d638a183))))),
    (.triStar 5 0 (.triStar 3 2 (.triStar 5 1 (.triStar 3 1 (.failExc10 2 0 8 0x4d55083cc2c7 (.failContra10 2 1 6 0x5d638a183)))))),
    (.triStar 7 0 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cc207 (.failContra10 2 1 6 0x5d638a183)))))
  ], by decide +kernel⟩

private theorem certsShard3_c9_g7_ok :
    ∃ ts, checkModelList modelsShard3_c9_g7 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 7 1 (.triStar 4 2 (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 5 0x13489203 (.failContra10 2 2 7 0x186913ce407)))))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 7 2 (.failExc10 3 0 7 0x1859a390302 (.failContra10 3 2 6 0x6523c81c6))))),
    (.triStar 6 0 (.triStar 7 0 (.triStar 7 1 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.triStar 7 2 (.failExc10 3 0 6 0x3156d9402 (.failContra10 3 1 5 0x1a511244))))))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cc207 (.failContra10 2 1 6 0x616389185)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c9` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c9_ok :
    ∃ ts, checkModelList modelsShard3_c9 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c9_g0_ok) certsShard3_c9_g1_ok) certsShard3_c9_g2_ok) certsShard3_c9_g3_ok) certsShard3_c9_g4_ok) certsShard3_c9_g5_ok) certsShard3_c9_g6_ok) certsShard3_c9_g7_ok

private theorem certsShard3_c10_g0_ok :
    ∃ ts, checkModelList modelsShard3_c10_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 0 (.triStar 2 0 (.triStar 5 2 (.triStar 7 2 (.failExc10 3 0 7 0x1855038d302 (.failContra10 3 1 6 0x51244a245))))))),
    (.triStar 2 0 (.triStar 7 2 (.failExc10 3 0 9 0x1869758e40d302 (.failContra10 3 1 7 0x1b51344a245)))),
    (.triStar 4 2 (.triStar 7 0 (.triStar 2 0 (.triStar 5 2 (.failExc10 3 0 7 0x1b5d038d302 (.failContra10 3 1 6 0x4d150a245)))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 6 0x3c84944c7 (.failContra10 2 1 6 0x5d6389185)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c10_g1_ok :
    ∃ ts, checkModelList modelsShard3_c10_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x1551230f207 (.failContra10 2 1 6 0x5d6389185))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x144d530f207 (.failContra10 2 1 6 0x5895ce185)))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 2 2 (.triStar 4 2 (.triStar 6 2 (.triStar 7 2 (.triStar 5 2 (.failExc10 2 0 7 0x1350e2d1206 (.erase10 2 1 9 22 0 7 0x1858d24c1c3 (.erase10 2 1 9 22 2 6 0x616349303 (.erase10 2 1 13 22 3 4 0x58d247 (.triStar 22 2 (.failExc10 3 0 6 0x4da34c210 (.failContra10 3 2 6 0x6d73c91c6))))))))))))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 4 2 (.triStar 6 2 (.triStar 7 2 (.triStar 2 1 (.triStar 5 2 (.failExc10 3 2 6 0x6963c91c6 (.erase10 3 0 8 20 2 9 0xe34c21b614497 (.erase10 3 0 8 24 3 8 0x51761038d308 (.erase10 3 0 8 27 3 8 0x4976ce350308 (.erase10 3 0 12 20 1 8 0x49851738d20c (.erase10 3 0 13 18 3 8 0x5d449038d20c (.erase10 3 0 14 18 2 7 0x185d238d308 (.erase10 3 0 14 20 1 6 0x6d440e308 (.erase10 3 0 14 23 1 8 0x6125d038d308 (.erase10 3 0 16 18 3 6 0x48e34c408 (.failExc10 4 0 6 0x490207185 (.failContra10 4 2 5 0x1750e302)))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c10_g2_ok :
    ∃ ts, checkModelList modelsShard3_c10_g2 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 5 2 (.triStar 6 2 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 2 6 0x6da3c91c6 (.erase10 2 0 8 18 1 9 0x1355448e40d20c (.erase10 2 0 8 19 2 7 0x164d0392308 (.erase10 2 0 8 19 3 8 0x51348e350308 (.triStar 8 1 (.erase10 2 0 8 20 3 9 0x155124ce40d308 (.erase10 2 0 8 21 2 6 0x34c515488 (.erase10 2 0 8 21 3 7 0x154d038d308 (.erase10 2 0 12 20 2 5 0x13414308 (.erase10 2 0 12 22 1 4 0x594308 (.erase10 2 0 13 18 1 7 0x1349038d308 (.erase10 2 0 13 18 2 6 0x3504d4488 (.erase10 2 0 13 19 3 6 0x4d038d308 (.triStar 19 2 (.erase10 2 0 13 22 3 5 0x1648d308 (.erase10 2 0 14 18 1 4 0x48e348 (.erase10 2 0 16 18 2 4 0x49038d (.failExc10 3 0 5 0x1654d205 (.failContra10 3 1 5 0x14490302))))))))))))))))))))))))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 5 2 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 9 0x144954ce35020c (.failContra10 2 2 6 0x6896cf1c6))))))),
    (.triStar 6 0 (.triStar 5 2 (.failExc10 2 1 7 0x1761628d307 (.failContra10 2 2 6 0x6993cb143)))),
    (.triStar 6 0 (.triStar 7 0 (.triStar 5 1 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 4 0 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 9 0x144d548d38c210 (.failContra10 2 1 5 0x185d1283)))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c10_g3_ok :
    ∃ ts, checkModelList modelsShard3_c10_g3 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 9 0x1349650d40e308 (.failContra10 2 1 6 0x61744a103)))))))),
    (.triStar 6 0 (.triStar 7 0 (.triStar 5 1 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 4 0 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 9 0x164954cd40e308 (.failContra10 2 1 5 0x185d1283))))))))))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 6 0x5d534c185 (.failContra10 2 2 7 0x1961140f387))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x5d634c185 (.failContra10 2 2 7 0x1a65840f387)))))
  ], by decide +kernel⟩

private theorem certsShard3_c10_g4_ok :
    ∃ ts, checkModelList modelsShard3_c10_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x5d534c185 (.failContra10 2 2 6 0x60e68f447)))))),
    (.triStar 7 1 (.triStar 6 2 (.triStar 2 0 (.failExc10 3 0 7 0x1b49840e205 (.failContra10 3 1 7 0x1a4d744c2c4))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 0 7 0x154d240e205 (.failContra10 2 1 7 0x1859744c283)))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 4 2 (.triStar 7 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d440e205 (.failContra10 2 1 4 0x651303)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c10_g5_ok :
    ∃ ts, checkModelList modelsShard3_c10_g5 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 8 0x408395513485 (.failContra10 2 1 7 0x196112ca303))))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 8 0x5544c92ca203 (.failContra10 2 1 6 0x5d634c185)))))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1551348b289203 (.failContra10 2 1 6 0x5d634c185))),
    (.triStar 7 0 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d23c81c4 (.failContra10 2 1 7 0x1755438b246)))))
  ], by decide +kernel⟩

private theorem certsShard3_c10_g6_ok :
    ∃ ts, checkModelList modelsShard3_c10_g6 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 7 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d23c81c4 (.failContra10 2 1 7 0x1458e30b246)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c10` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c10_ok :
    ∃ ts, checkModelList modelsShard3_c10 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c10_g0_ok) certsShard3_c10_g1_ok) certsShard3_c10_g2_ok) certsShard3_c10_g3_ok) certsShard3_c10_g4_ok) certsShard3_c10_g5_ok) certsShard3_c10_g6_ok

end ClassicalSchur.TriangleRamseyFour62
