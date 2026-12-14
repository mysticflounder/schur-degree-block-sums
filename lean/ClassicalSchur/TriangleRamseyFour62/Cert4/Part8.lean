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
# Mode-1 refutation certificates, shard 4, part 8 (chunks 25 to 27, 72 models, 595 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c25_g0_ok :
    ∃ ts, checkModelList modelsShard4_c25_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 1 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.triStar 7 1 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x6d7248143 (.erase10 2 2 13 19 1 9 0x1459a4d138f350 (.erase10 2 2 13 20 1 7 0xe3d56944cd (.erase10 2 2 13 20 3 9 0x166944d13903cd (.triStar 13 0 (.erase10 2 2 13 21 3 7 0x1a5533903cd (.erase10 2 2 13 22 1 6 0x6963d04cd (.erase10 2 2 14 19 1 8 0x5944cf45038d (.erase10 2 2 14 20 3 7 0x1550f45038d (.erase10 2 2 14 21 0 6 0x3da55338d (.erase10 2 2 14 22 3 4 0x5944ce (.triStar 14 1 (.erase10 2 2 15 19 0 6 0x4d140f38d (.erase10 2 2 15 20 1 4 0x5133ce (.erase10 2 2 15 20 3 7 0x1551140f38d (.triStar 15 0 (.erase10 2 2 15 22 3 4 0x58f38d (.failExc10 3 0 5 0xa6963c2 (.failContra10 3 2 6 0x5114091c4)))))))))))))))))))))))))))),
    (.triStar 2 2 (.failExc10 4 0 9 0x176d950840e2c7 (.failContra10 4 1 6 0x695449183))),
    (.triStar 4 1 (.failExc10 3 0 6 0x65740b1c2 (.failContra10 3 2 9 0x136d650d3cc205))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 7 1 (.triStar 4 1 (.triStar 3 1 (.triStar 3 2 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 2 6 0x5d5450103 (.erase10 2 0 8 18 2 9 0x166d260d2ca20f (.erase10 2 0 8 18 3 8 0x59b48f34b20a (.erase10 2 0 8 22 1 6 0x58f34b288 (.erase10 2 0 8 22 3 5 0x1648f348 (.triStar 22 2 (.erase10 2 0 8 27 1 7 0x166cf34b288 (.erase10 2 0 8 27 3 7 0x1648f35b288 (.erase10 2 0 10 22 3 4 0x6d6288 (.erase10 2 0 10 26 1 7 0xb3da6d2288 (.erase10 2 0 10 26 3 5 0xb696288 (.triStar 10 2 (.erase10 2 0 13 18 3 5 0x1a352288 (.triStar 18 1 (.erase10 2 0 13 27 3 6 0x6cf34b288 (.failExc10 4 0 6 0x6913c81c6 (.failContra10 4 2 5 0x1434a6c2)))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c25_g1_ok :
    ∃ ts, checkModelList modelsShard4_c25_g1 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 0 (.triStar 7 1 (.triStar 6 0 (.triStar 6 1 (.triStar 4 0 (.failExc10 2 1 6 0x48c60b1c6 (.failContra10 2 2 9 0x144d669140e34f)))))))),
    (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 8 0x5984883cd2c5 (.failContra10 2 1 5 0x194ce303))))))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x616289103 (.failContra10 2 1 6 0x65530b1c6)))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 8 0x69260d20f2c5 (.failContra10 2 1 6 0x6d338c286))))))
  ], by decide +kernel⟩

private theorem certsShard4_c25_g2_ok :
    ∃ ts, checkModelList modelsShard4_c25_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 2 1 (.failExc10 3 0 7 0x1749020e2c7 (.failContra10 3 1 6 0x6d1185102)))),
    (.triStar 2 0 (.failExc10 3 1 6 0x617289185 (.failContra10 3 2 9 0x136d548f34c204))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 8 0x5d949020e2c7 (.failContra10 2 1 6 0x61344a143))))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1649920f346 (.failContra10 2 1 6 0x61330a143))))
  ], by decide +kernel⟩

private theorem certsShard4_c25_g3_ok :
    ∃ ts, checkModelList modelsShard4_c25_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 0 7 0x156d82cf346 (.failContra10 2 1 6 0x65238c144)))))),
    (.triStar 2 2 (.triStar 7 0 (.triStar 6 1 (.triStar 2 0 (.triStar 6 0 (.triStar 4 0 (.triStar 5 1 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x59230b185 (.erase10 2 2 13 19 1 8 0x5544d744f350 (.erase10 2 2 13 20 1 9 0x156945d13ce350 (.erase10 2 2 13 20 3 8 0x55a51140f34e (.erase10 2 2 13 21 0 6 0x55140f38d (.erase10 2 2 13 21 3 5 0x155103cd (.erase10 2 2 13 26 0 7 0x1569140f38d (.erase10 2 2 13 26 3 7 0x155103da38d (.triStar 13 1 (.erase10 2 2 14 19 0 7 0x1151341a38d (.erase10 2 2 14 19 3 6 0x45569338d (.triStar 19 1 (.failExc10 3 0 5 0x1a5d0382 (.failContra10 3 1 7 0x1864b291245))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 5 2 (.triStar 2 2 (.triStar 6 2 (.triStar 2 1 (.triStar 5 0 (.triStar 6 0 (.triStar 7 2 (.failExc10 4 0 7 0xd65741a545 (.erase10 4 1 15 27 2 6 0x6d63cb282 (.failExc10 5 2 7 0x14653251307 (.erase10 5 1 8 18 2 7 0x154903c80c2 (.failExc10 6 0 6 0x65344c0c2 (.failContra10 6 1 8 0x5126ca24e20f)))))))))))))),
    (.triStar 2 0 (.triStar 3 2 (.triStar 6 1 (.triStar 6 2 (.triStar 3 1 (.triStar 5 2 (.triStar 6 0 (.triStar 7 1 (.triStar 2 1 (.triStar 4 2 (.failExc10 2 1 6 0x6143491c6 (.erase10 2 0 8 18 2 8 0x55b5d230b388 (.erase10 2 0 8 21 3 7 0x175522d1388 (.erase10 2 0 8 23 3 7 0x1b5d52d1388 (.erase10 2 0 11 18 2 5 0x1748e2c8 (.erase10 2 0 11 21 1 6 0x3975522c8 (.erase10 2 0 11 23 2 4 0x5d22c8 (.erase10 2 0 11 23 3 5 0x123972c8 (.erase10 2 0 12 18 1 6 0x48e44c2c8 (.erase10 2 0 12 21 1 5 0x1548c2c8 (.erase10 2 0 12 21 3 4 0x54c2c8 (.erase10 2 0 12 23 2 4 0x5d2308 (.erase10 2 0 12 23 3 4 0x5d530b (.triStar 23 1 (.erase10 2 0 14 21 3 6 0x55138c2c8 (.failExc10 3 0 6 0x5503881c6 (.failContra10 3 2 6 0x61434c244)))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c25_g4_ok :
    ∃ ts, checkModelList modelsShard4_c25_g4 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x6d724a203 (.failContra10 2 1 6 0x60c1c6144))))),
    (.triStar 6 1 (.triStar 4 0 (.triStar 6 0 (.triStar 6 2 (.failExc10 5 0 6 0x59238b103 (.failContra10 5 1 6 0x419615242)))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x49164f1c5 (.failContra10 2 2 6 0x55838a244)))))),
    (.triStar 4 1 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 0 7 0x1758f212345 (.failContra10 2 1 6 0x69838b183)))))
  ], by decide +kernel⟩

private theorem certsShard4_c25_g5_ok :
    ∃ ts, checkModelList modelsShard4_c25_g5 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 6 2 (.triStar 5 0 (.failExc10 3 0 6 0x65640e1c5 (.failContra10 3 1 6 0x51744c284)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c25` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c25_ok :
    ∃ ts, checkModelList modelsShard4_c25 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c25_g0_ok) certsShard4_c25_g1_ok) certsShard4_c25_g2_ok) certsShard4_c25_g3_ok) certsShard4_c25_g4_ok) certsShard4_c25_g5_ok

private theorem certsShard4_c26_g0_ok :
    ∃ ts, checkModelList modelsShard4_c26_g0 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 7 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x16612311386 (.failContra10 2 1 6 0x6553491c5)))))),
    (.triStar 6 2 (.failExc10 2 0 6 0x65740e1c5 (.failContra10 2 1 9 0x136d648b44c284))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 7 0x1859230a248 (.failContra10 2 2 7 0x1551338f351))))))),
    (.triStar 4 1 (.triStar 5 0 (.triStar 6 2 (.failExc10 2 0 6 0x6d640e1c5 (.failContra10 2 2 7 0x174cc3da246)))))
  ], by decide +kernel⟩

private theorem certsShard4_c26_g1_ok :
    ∃ ts, checkModelList modelsShard4_c26_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 7 1 (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 5 0x184913c4 (.failContra10 2 2 7 0x1550e34a243))))))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x609648103 (.failContra10 2 1 6 0x69734b286)))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x6086c9143 (.failContra10 2 1 7 0x1955734c2c6))))),
    (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x65734b185 (.failContra10 2 2 8 0x5924ce4503c7))))
  ], by decide +kernel⟩

private theorem certsShard4_c26_g2_ok :
    ∃ ts, checkModelList modelsShard4_c26_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 5 1 (.triStar 2 1 (.failExc10 2 2 7 0x145d1409344 (.erase10 2 0 8 24 1 7 0x1960f2881c6 (.failExc10 3 0 7 0x1859238c20a (.failContra10 3 1 6 0x5cd1c6102))))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x6486c9143 (.failContra10 2 1 7 0x1349828d2c6))))),
    (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 7 0 (.triStar 6 2 (.triStar 7 2 (.triStar 6 1 (.failExc10 2 2 8 0x5156113903c7 (.erase10 2 1 11 18 3 5 0x1748d2c5 (.erase10 2 1 12 18 0 6 0x48d30b185 (.failExc10 3 0 6 0x60f1c6142 (.failContra10 3 1 6 0x48e30b288)))))))))))),
    (.triStar 7 0 (.triStar 4 1 (.triStar 3 2 (.triStar 4 0 (.triStar 2 1 (.triStar 5 0 (.triStar 6 2 (.triStar 4 2 (.triStar 7 2 (.triStar 2 0 (.triStar 6 1 (.failExc10 2 2 8 0x5944d13903c7 (.erase10 2 0 8 23 2 6 0x6d7248283 (.erase10 2 0 9 23 3 6 0x5ca248103 (.triStar 23 2 (.erase10 2 1 12 18 2 6 0x55234c2c6 (.erase10 2 1 13 18 3 6 0x48d30b185 (.triStar 18 2 (.failExc10 3 1 6 0x64d2481c6 (.failContra10 3 2 6 0x5542902c4))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c26_g3_ok :
    ∃ ts, checkModelList modelsShard4_c26_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 0 (.triStar 7 0 (.triStar 6 1 (.failExc10 2 0 6 0x6563c81c5 (.failContra10 2 1 7 0x1260e30b283)))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 4 0 6 0x49444f2c2 (.failContra10 4 2 6 0x6da3891c5))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 3 0 6 0x3596963c2 (.failContra10 3 2 6 0x5533891c5))))),
    (.triStar 4 2 (.failExc10 2 0 9 0x1b61651038d206 (.failContra10 2 1 6 0x48a5d1143)))
  ], by decide +kernel⟩

private theorem certsShard4_c26_g4_ok :
    ∃ ts, checkModelList modelsShard4_c26_g4 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 3 1 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 2 8 0x5d350e4503c7 (.erase10 2 0 8 25 3 5 0x1b649203 (.triStar 25 1 (.failExc10 3 2 6 0x4ca54c207 (.erase10 3 1 9 18 0 7 0x126512c9144 (.erase10 3 1 9 20 3 5 0x19511244 (.triStar 20 0 (.failExc10 4 2 6 0x48e64b247 (.erase10 4 0 13 19 1 6 0x51344d3c2 (.erase10 4 0 13 19 2 7 0x144d134f142 (.erase10 4 0 17 19 3 4 0x4d1345 (.triStar 19 1 (.failExc10 5 2 5 0x15351247 (.erase10 5 1 15 27 3 5 0x1b4cf202 (.triStar 27 0 (.failExc10 6 0 6 0x551308143 (.failContra10 6 1 6 0x68f389102))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 6 0 (.triStar 7 2 (.failExc10 3 1 6 0x5d944a245 (.failContra10 3 2 6 0x5533081c4))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 7 0 (.triStar 7 2 (.triStar 5 1 (.failExc10 3 0 7 0x1358d21a406 (.failContra10 3 1 6 0x51744b285))))))),
    (.triStar 2 0 (.triStar 5 1 (.triStar 5 2 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 6 2 (.triStar 3 1 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 1 6 0x553349183 (.erase10 2 0 8 18 1 6 0x6d238b448 (.erase10 2 0 8 18 2 8 0x61958c2d1212 (.erase10 2 0 8 22 3 7 0x1859244e2c8 (.triStar 8 2 (.erase10 2 0 8 24 3 7 0x1859130e2c8 (.erase10 2 0 8 25 3 6 0x2d848c648 (.erase10 2 0 11 18 2 5 0x1848e2c8 (.erase10 2 0 11 24 2 4 0x6122c8 (.erase10 2 0 11 24 3 5 0x123982c8 (.erase10 2 0 11 25 3 6 0x59164c2c8 (.erase10 2 0 12 18 1 6 0x48e44c2c8 (.erase10 2 0 12 22 3 4 0x58c2c8 (.erase10 2 0 12 24 2 4 0x612308 (.erase10 2 0 12 24 3 4 0x61630b (.triStar 24 1 (.erase10 2 0 14 18 1 4 0x48e308 (.erase10 2 0 14 22 3 5 0x1b3962c8 (.erase10 2 0 14 25 2 4 0x65238b (.erase10 2 0 14 25 3 4 0x65638b (.triStar 14 1 (.failExc10 3 0 7 0x1a356390206 (.failContra10 3 2 5 0x1954c244)))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c26_g5_ok :
    ∃ ts, checkModelList modelsShard4_c26_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x616288103 (.failContra10 2 2 6 0x3936973c7))))),
    (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 7 0x1755b40d206 (.failContra10 2 2 6 0x6963091c4))))),
    (.triStar 6 1 (.triStar 5 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 8 0x6d85492ca203 (.failContra10 2 1 6 0x65434c184))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c26` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c26_ok :
    ∃ ts, checkModelList modelsShard4_c26 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c26_g0_ok) certsShard4_c26_g1_ok) certsShard4_c26_g2_ok) certsShard4_c26_g3_ok) certsShard4_c26_g4_ok) certsShard4_c26_g5_ok

private theorem certsShard4_c27_g0_ok :
    ∃ ts, checkModelList modelsShard4_c27_g0 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 5 1 (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x615289203 (.failContra10 2 1 6 0x65234c184)))))),
    (.triStar 5 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 7 0x1b5d940d206 (.failContra10 2 2 6 0x5543091c3))))),
    (.triStar 6 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 8 0x5d94913483c5 (.failContra10 2 2 6 0x61538a1c4))))),
    (.triStar 5 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 8 0x6d850b3cc207 (.failContra10 2 1 6 0x65738a183))))))
  ], by decide +kernel⟩

private theorem certsShard4_c27_g1_ok :
    ∃ ts, checkModelList modelsShard4_c27_g1 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 2 (.triStar 3 1 (.triStar 5 1 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 0 5 0x1b609203 (.failContra10 2 2 5 0x144d13c7)))))))),
    (.triStar 7 0 (.triStar 2 0 (.triStar 7 2 (.failExc10 3 0 9 0x1a5d564e40d302 (.failContra10 3 1 6 0x59844a245))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x1949b30f207 (.failContra10 2 1 6 0x615389185)))))),
    (.triStar 5 1 (.triStar 2 2 (.triStar 6 2 (.triStar 7 2 (.triStar 2 1 (.triStar 5 2 (.failExc10 3 0 9 0x1359968e34c210 (.failContra10 3 2 6 0x5543c91c6))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c27_g2_ok :
    ∃ ts, checkModelList modelsShard4_c27_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 7 1 (.triStar 2 1 (.triStar 5 2 (.triStar 6 2 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 2 6 0x50968f1c6 (.erase10 2 0 8 18 1 8 0x59b5cd40c488 (.erase10 2 0 8 22 2 7 0x1b59238d308 (.erase10 2 0 8 22 3 9 0x176d648e40d308 (.erase10 2 0 8 25 2 7 0x17650392308 (.erase10 2 0 8 25 3 4 0x656488 (.erase10 2 0 8 27 3 6 0x3964906c8 (.erase10 2 0 12 22 2 7 0x17412356308 (.erase10 2 0 12 23 1 5 0x195d6308 (.erase10 2 0 12 27 2 5 0x1b5d2308 (.erase10 2 0 13 18 1 7 0x1949038d308 (.erase10 2 0 13 18 2 4 0x592348 (.erase10 2 0 14 18 1 4 0x48e348 (.erase10 2 0 16 18 2 4 0x49038d (.failExc10 3 0 7 0x1358f44d205 (.failContra10 3 1 5 0x1b490302))))))))))))))))))))))))),
    (.triStar 6 0 (.triStar 7 0 (.triStar 5 1 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 4 0 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 9 0x1949b5cd40e308 (.failContra10 2 1 5 0x184d1283))))))))))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x61234c185 (.failContra10 2 2 6 0x50e54f447)))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 7 0x1b59840e205 (.failContra10 2 1 8 0x51948b44c283)))))
  ], by decide +kernel⟩

private theorem certsShard4_c27_g3_ok :
    ∃ ts, checkModelList modelsShard4_c27_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 9 0x1b61650b289203 (.failContra10 2 1 6 0x65734c185))),
    (.triStar 3 0 (.triStar 7 0 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 6 0x6563c81c4 (.failContra10 2 1 6 0x61230e2c6)))))),
    (.triStar 5 1 (.triStar 2 1 (.triStar 5 2 (.triStar 6 1 (.triStar 4 2 (.triStar 7 2 (.failExc10 3 0 9 0x1a65648d3cc211 (.failContra10 3 1 6 0x6d340b182)))))))),
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x1961640e205 (.failContra10 2 1 9 0x1a55349130b284))))
  ], by decide +kernel⟩

private theorem certsShard4_c27_g4_ok :
    ∃ ts, checkModelList modelsShard4_c27_g4 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x1b4884573c4 (.failContra10 2 2 6 0x59438a1c3))))),
    (.triStar 3 1 (.triStar 2 2 (.triStar 5 0 (.triStar 2 0 (.triStar 5 1 (.triStar 6 0 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x1569140f387 (.erase10 2 1 12 19 0 7 0x164cd30b185 (.failExc10 3 0 6 0x69740e185 (.failContra10 3 1 7 0x1364c2912c9))))))))))))),
    (.triStar 7 1 (.triStar 2 2 (.triStar 6 2 (.triStar 2 0 (.triStar 4 2 (.triStar 7 2 (.triStar 6 1 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 1 7 0x1961338d304 (.failExc10 3 2 6 0x6523cd102 (.erase10 3 0 8 22 3 5 0x1a590205 (.triStar 22 2 (.erase10 2 0 11 18 3 6 0x48f2c81c5 (.triStar 18 2 (.failContra10 3 1 9 0x154d46c944c2ca)))))))))))))))),
    (.triStar 5 0 (.failExc10 2 1 9 0x126954ca44c2c4 (.failContra10 2 2 6 0x6d73491c3)))
  ], by decide +kernel⟩

private theorem certsShard4_c27_g5_ok :
    ∃ ts, checkModelList modelsShard4_c27_g5 ts = true :=
  ⟨[
    (.triStar 3 2 (.failExc10 2 0 6 0x5d148f184 (.failContra10 2 1 9 0x196154d034c2c5))),
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 8 0x49a5ce350206 (.failContra10 2 1 9 0x1b5944d130b284)))),
    (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 6 0x61640e184 (.failContra10 2 2 6 0x5d43c91c5)))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 5 0 (.triStar 4 2 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x195c9203 (.failContra10 2 1 6 0x59334c38b))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c27_g6_ok :
    ∃ ts, checkModelList modelsShard4_c27_g6 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 0 (.triStar 4 2 (.triStar 3 0 (.triStar 5 0 (.triStar 5 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 5 0x1b649203 (.failContra10 2 1 9 0x1a59848a38d30b))))))))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 1 7 0x1358d30e2c5 (.failContra10 2 2 6 0x5d444f1c6)))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 7 2 (.failExc10 2 1 8 0x55260d30e2c5 (.failContra10 2 2 6 0x4cf5111c6))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x616288103 (.failContra10 2 1 9 0x1955348e34c2c5)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c27` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c27_ok :
    ∃ ts, checkModelList modelsShard4_c27 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c27_g0_ok) certsShard4_c27_g1_ok) certsShard4_c27_g2_ok) certsShard4_c27_g3_ok) certsShard4_c27_g4_ok) certsShard4_c27_g5_ok) certsShard4_c27_g6_ok

end ClassicalSchur.TriangleRamseyFour62
