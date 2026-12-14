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
# Mode-1 refutation certificates, shard 5, part 5 (chunks 8 to 9, 64 models, 320 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c8_g0_ok :
    ∃ ts, checkModelList modelsShard5_c8_g0 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 1 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 2 6 0x5d440b144)))),
    (.triStar 8 2 (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 1 7 0x1a4d234a245))))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 7 0 (.failExc10 2 0 7 0x1649a40d247 (.failContra10 2 1 6 0x55330a203))))),
    (.triStar 8 2 (.failExc10 2 0 6 0x69744e183 (.failContra10 2 1 9 0x1661348d3ca245)))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g1_ok :
    ∃ ts, checkModelList modelsShard5_c8_g1 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 4 1 (.triStar 5 0 (.failExc10 3 1 6 0x612409102 (.failContra10 3 2 7 0x1651534c2c7))))),
    (.triStar 3 0 (.triStar 7 1 (.triStar 6 2 (.failExc10 2 0 6 0x69644d203 (.failContra10 2 1 7 0x185d23ce244))))),
    (.triStar 7 1 (.triStar 8 2 (.triStar 7 0 (.failExc10 2 0 6 0x61544d203 (.failContra10 2 1 7 0x175123cb244))))),
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x69644d203 (.failContra10 2 1 6 0x6173ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g2_ok :
    ∃ ts, checkModelList modelsShard5_c8_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 6 0x592349207 (.failContra10 2 2 6 0x55330a185)))),
    (.triStar 7 0 (.triStar 8 2 (.triStar 7 1 (.failExc10 2 0 6 0x61544d203 (.failContra10 2 1 7 0x174943cb244))))),
    (.triStar 8 1 (.triStar 6 0 (.failExc10 5 1 6 0x65440b1c3 (.failContra10 5 2 6 0x5d2389102)))),
    (.triStar 3 1 (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 6 0x6173ce103 (.failContra10 2 2 7 0x145532cc285)))))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g3_ok :
    ∃ ts, checkModelList modelsShard5_c8_g3 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 1 (.triStar 5 1 (.triStar 8 1 (.triStar 4 1 (.triStar 3 2 (.triStar 5 2 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 1 6 0x64d205103 (.erase10 2 0 9 21 2 8 0x4985cf390255 (.erase10 2 0 9 23 2 6 0x55738c3c9 (.erase10 2 0 9 23 3 7 0x125d53903c9 (.erase10 2 0 9 24 1 6 0x318490549 (.erase10 2 0 9 24 3 8 0x4985d030f389 (.erase10 2 0 9 26 3 6 0x41748c689 (.erase10 2 0 12 18 3 7 0x1260f40e309 (.erase10 2 0 12 23 2 6 0x6173ce309 (.erase10 2 0 12 23 3 4 0x5d2309 (.triStar 12 1 (.failExc10 3 0 6 0x5d03cd1c4 (.failContra10 3 1 5 0x1a48c242)))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 7 2 (.triStar 8 0 (.triStar 5 2 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 0 6 0x69644d203 (.failContra10 2 1 9 0x154d260e30a24f))))))))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 6 0x69644d203 (.failContra10 2 1 7 0x154983cc244))))),
    (.triStar 6 1 (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x65644d203 (.failContra10 2 1 7 0x184953cc244)))))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g4_ok :
    ∃ ts, checkModelList modelsShard5_c8_g4 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 6 0 (.failExc10 3 0 6 0x65640d184 (.failContra10 3 2 6 0x55330a205)))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 5 2 (.triStar 7 2 (.triStar 6 0 (.triStar 8 0 (.failExc10 2 0 6 0x69644d203 (.failContra10 2 1 9 0x154d260e3cc289)))))))),
    (.triStar 4 2 (.triStar 7 2 (.triStar 5 0 (.failExc10 2 0 6 0x592349206 (.failContra10 2 1 7 0x154d83cc283))))),
    (.triStar 7 1 (.triStar 7 2 (.triStar 5 0 (.failExc10 2 1 7 0x154d83cc283 (.failContra10 2 2 6 0x65440b144)))))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g5_ok :
    ∃ ts, checkModelList modelsShard5_c8_g5 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 2 2 (.triStar 7 0 (.failExc10 5 1 7 0x1a4d644d284 (.failContra10 5 2 6 0x6123c90c2))))),
    (.triStar 3 2 (.triStar 3 0 (.failExc10 2 0 6 0x69544c207 (.failContra10 2 1 6 0x6173ce144)))),
    (.triStar 3 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 1 (.triStar 6 1 (.triStar 4 2 (.triStar 6 0 (.triStar 6 2 (.triStar 3 2 (.triStar 7 2 (.failExc10 2 0 9 0x1855748d40f389 (.failContra10 2 2 7 0x144d930b285)))))))))))),
    (.triStar 8 1 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 0 6 0x6924491c5 (.failContra10 2 1 7 0x164d83cd283)))))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g6_ok :
    ∃ ts, checkModelList modelsShard5_c8_g6 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1749a40e246 (.failContra10 2 1 6 0x59330a1c3))))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1959449138c283 (.failContra10 2 1 6 0x5d53cd144))),
    (.triStar 3 0 (.failExc10 2 1 6 0x5d53cd144 (.failContra10 2 2 6 0x61340b1c6))),
    (.triStar 3 0 (.failExc10 2 1 6 0x5d53cd144 (.failContra10 2 2 6 0x61340b1c6)))
  ], by decide +kernel⟩

private theorem certsShard5_c8_g7_ok :
    ∃ ts, checkModelList modelsShard5_c8_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.failExc10 2 1 6 0x5d53cd144 (.failContra10 2 2 6 0x4d22ca1c6)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x5d53cd144 (.failContra10 2 2 6 0x61240a1c6)))),
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 9 2 (.triStar 3 0 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c8` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c8_ok :
    ∃ ts, checkModelList modelsShard5_c8 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c8_g0_ok) certsShard5_c8_g1_ok) certsShard5_c8_g2_ok) certsShard5_c8_g3_ok) certsShard5_c8_g4_ok) certsShard5_c8_g5_ok) certsShard5_c8_g6_ok) certsShard5_c8_g7_ok

private theorem certsShard5_c9_g0_ok :
    ∃ ts, checkModelList modelsShard5_c9_g0 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 3 0 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 9 2 (.triStar 7 0 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 7 0x134973cb284)))),
    (.triStar 9 2 (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 7 0x174d23cb284))))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 7 0x1951244c288 (.failContra10 2 2 6 0x610247185))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g1_ok :
    ∃ ts, checkModelList modelsShard5_c9_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 8 2 (.triStar 4 1 (.failExc10 2 0 7 0x1651240f289 (.failContra10 2 1 6 0x65738c103))))),
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 5 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 2 6 0x61340b246)))),
    (.triStar 5 2 (.triStar 9 2 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 6 0x5d23ca1c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g2_ok :
    ∃ ts, checkModelList modelsShard5_c9_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 3 0 (.triStar 9 2 (.triStar 6 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 7 0x175523cd284)))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g3_ok :
    ∃ ts, checkModelList modelsShard5_c9_g3 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 7 0x174d23cb284))))),
    (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 6 0x65244a248 (.failContra10 2 2 6 0x61440c185)))),
    (.triStar 3 2 (.triStar 8 2 (.triStar 9 1 (.triStar 4 1 (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 9 0x1851648c40f34a (.failContra10 2 1 6 0x5ce247103)))))))),
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x5d53cd144))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g4_ok :
    ∃ ts, checkModelList modelsShard5_c9_g4 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 6 2 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 6 0x55234a1c4)))),
    (.triStar 9 2 (.triStar 5 2 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 6 0x5d23ca1c4)))),
    (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 6 0x65244a248 (.failContra10 2 1 6 0x5d53cd103)))),
    (.triStar 8 2 (.triStar 6 2 (.triStar 4 1 (.triStar 7 2 (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 9 0x1859448c40f34a (.failContra10 2 1 6 0x5d338b244))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g5_ok :
    ∃ ts, checkModelList modelsShard5_c9_g5 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 5 2 (.triStar 9 0 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 7 0x135522cd287))))),
    (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 6 0x65244a248 (.failContra10 2 1 6 0x55334b1c3)))),
    (.triStar 5 2 (.failExc10 2 1 6 0x5d338b183 (.failContra10 2 2 6 0x551207144))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 7 2 (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.triStar 8 2 (.failExc10 2 0 9 0x1551948f40d30a (.failContra10 2 1 6 0x5d338b246))))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g6_ok :
    ∃ ts, checkModelList modelsShard5_c9_g6 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 3 0 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 8 2 (.triStar 7 0 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 7 0x144973cc284)))),
    (.triStar 8 2 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x185123cc284)))))
  ], by decide +kernel⟩

private theorem certsShard5_c9_g7_ok :
    ∃ ts, checkModelList modelsShard5_c9_g7 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 1 (.failExc10 2 0 6 0x65244a247 (.failContra10 2 2 6 0x61340b205)))),
    (.triStar 7 2 (.triStar 4 1 (.failExc10 2 0 7 0x1755240f288 (.failContra10 2 1 6 0x61438b244)))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 6 0x5d53cd144)))),
    (.triStar 8 2 (.triStar 6 0 (.failExc10 2 0 6 0x65644e1c3 (.failContra10 2 1 7 0x144973cc284))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c9` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c9_ok :
    ∃ ts, checkModelList modelsShard5_c9 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c9_g0_ok) certsShard5_c9_g1_ok) certsShard5_c9_g2_ok) certsShard5_c9_g3_ok) certsShard5_c9_g4_ok) certsShard5_c9_g5_ok) certsShard5_c9_g6_ok) certsShard5_c9_g7_ok

end ClassicalSchur.TriangleRamseyFour62
