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
# Mode-1 refutation certificates, shard 4, part 7 (chunks 22 to 24, 69 models, 550 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c22_g0_ok :
    ∃ ts, checkModelList modelsShard4_c22_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 1 6 0x69838a243 (.failContra10 2 2 6 0x4145d3344)))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 1 7 0x1569830d2c5 (.failContra10 2 2 8 0x5d350e4503c6))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x1349928d2c5 (.failContra10 2 2 8 0x51854e4503c6))))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 1 9 0x1365648a34c2c5 (.failContra10 2 2 7 0x156d140f386))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g1_ok :
    ∃ ts, checkModelList modelsShard4_c22_g1 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 1 (.triStar 6 0 (.failExc10 2 1 6 0x593348143 (.failContra10 2 2 7 0x185103c92c4))))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 0 9 0x157195c7289203 (.failContra10 2 2 7 0x1b59344f386)))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 6 0x6973c7184 (.failContra10 2 2 8 0x515611349403)))))),
    (.triStar 6 0 (.triStar 4 0 (.failExc10 2 0 9 0x157195d138c1c4 (.failContra10 2 2 7 0x1b58f2ca403))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g2_ok :
    ∃ ts, checkModelList modelsShard4_c22_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x1c65640d1c5 (.failContra10 2 1 9 0x126954c944b284)))),
    (.triStar 6 1 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 8 0x55c5ca2091c3 (.failContra10 2 2 8 0x6d64cf391406))))))),
    (.triStar 3 1 (.failExc10 2 1 9 0x1b5944d12ca244 (.failContra10 2 2 6 0x6153c8185))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 3 0 (.triStar 5 2 (.triStar 6 2 (.triStar 4 2 (.failExc10 2 1 9 0x1b65258d30b28e (.failContra10 2 2 6 0x5d444f185))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g3_ok :
    ∃ ts, checkModelList modelsShard4_c22_g3 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 2 (.failExc10 2 0 9 0x1c65754a2481c3 (.failContra10 2 1 8 0x49a60d30e2c4)))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 9 0x195d348b30920a (.failContra10 2 2 7 0x185953d134e))))))),
    (.triStar 5 0 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x648185103 (.failContra10 2 1 6 0x5d230b287))))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 4 0 (.failExc10 2 0 6 0x6c8185103 (.failContra10 2 1 7 0x1348c2ca247)))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g4_ok :
    ∃ ts, checkModelList modelsShard4_c22_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 0 (.failExc10 2 0 6 0x648185103 (.failContra10 2 1 7 0x1368c24b287)))),
    (.triStar 7 2 (.triStar 3 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 0 5 0x1b48d287 (.failContra10 2 1 5 0x194ce2c3))))))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x648185103 (.failContra10 2 1 7 0x1258b289307)))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 2 (.failExc10 2 0 6 0x6c8185103 (.failContra10 2 1 6 0x5922cc287)))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g5_ok :
    ∃ ts, checkModelList modelsShard4_c22_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x5c8185103 (.failContra10 2 1 7 0x1959a30b247))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 0 6 0x608185103 (.failContra10 2 1 7 0x1668a24c2c7))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x648185103 (.failContra10 2 1 6 0x6122cc287))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 7 1 (.triStar 5 2 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 9 0x154986c83ca24d (.failContra10 2 1 6 0x64b4ce1c6))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g6_ok :
    ∃ ts, checkModelList modelsShard4_c22_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x6d8248143 (.failContra10 2 1 6 0x59230a1c6)))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x657248103 (.failContra10 2 2 9 0x1355b61140f34e)))))))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x658248144 (.failContra10 2 1 6 0x59230a1c6)))),
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x6d9248143 (.failContra10 2 1 6 0x61230a1c6))))
  ], by decide +kernel⟩

private theorem certsShard4_c22_g7_ok :
    ∃ ts, checkModelList modelsShard4_c22_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 8 0x5984883cd286 (.failContra10 2 1 6 0x5d32c91c3)))),
    (.triStar 3 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 7 0 (.failExc10 2 0 6 0x6d7248144 (.failContra10 2 1 5 0x1948b286))))))),
    (.triStar 4 0 (.triStar 4 1 (.failExc10 2 0 6 0x6d8248143 (.failContra10 2 1 6 0x59230a1c6)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x697248103 (.failContra10 2 1 6 0x65230a1c6))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c22` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c22_ok :
    ∃ ts, checkModelList modelsShard4_c22 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c22_g0_ok) certsShard4_c22_g1_ok) certsShard4_c22_g2_ok) certsShard4_c22_g3_ok) certsShard4_c22_g4_ok) certsShard4_c22_g5_ok) certsShard4_c22_g6_ok) certsShard4_c22_g7_ok

private theorem certsShard4_c23_g0_ok :
    ∃ ts, checkModelList modelsShard4_c23_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 1 (.triStar 7 1 (.failExc10 2 0 8 0x5d84883cd286 (.failContra10 2 1 6 0x4ce64b1c5))))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 4 1 (.triStar 3 0 (.triStar 6 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 1 (.triStar 6 2 (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 6 0x6d9248103 (.erase10 2 1 11 18 3 5 0x1848b286 (.triStar 18 0 (.erase10 2 2 13 19 1 8 0x4d75543903cd (.erase10 2 2 13 19 3 8 0x40f5d46954cd (.erase10 2 2 13 20 3 7 0x175543903cd (.erase10 2 2 13 23 3 4 0x5d54cd (.erase10 2 2 14 19 1 8 0x5174d140f38d (.erase10 2 2 14 20 1 7 0x174cf41438d (.erase10 2 2 14 20 3 8 0x5d351140f38d (.triStar 14 0 (.erase10 2 2 14 21 3 5 0x1551338d (.triStar 21 0 (.erase10 2 2 17 20 0 5 0x144d138d (.failExc10 3 1 6 0x64e2c81c5 (.failContra10 3 2 6 0x51140c244))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 7 2 (.triStar 3 0 (.triStar 7 1 (.triStar 4 0 (.triStar 5 0 (.triStar 6 2 (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x698248144 (.erase10 2 1 10 18 0 6 0x4d22ca646 (.erase10 2 1 10 18 2 7 0x1348c2ca1c6 (.erase10 2 1 10 19 3 4 0x4d2287 (.erase10 2 1 12 19 0 6 0x4cc2ca1c6 (.erase10 2 2 13 20 1 7 0x1139755435b (.erase10 2 2 13 20 3 8 0x55b51140f38d (.erase10 2 2 13 21 3 8 0x5d55113903cd (.erase10 2 2 13 22 0 8 0x4503d759550d (.erase10 2 2 13 23 1 5 0xf5d638d (.erase10 2 2 13 23 3 7 0x1751140e3cd (.erase10 2 2 14 20 1 5 0x163d438d (.erase10 2 2 14 21 0 5 0x1655438d (.erase10 2 2 14 21 1 5 0x1441538d (.erase10 2 2 14 23 1 7 0x1751140f38d (.erase10 2 2 15 23 3 4 0x5d43cd (.triStar 15 1 (.erase10 2 2 17 20 3 6 0x51140f38d (.erase10 2 2 17 21 0 5 0x1551138d (.erase10 2 2 17 21 3 4 0x55138d (.triStar 21 1 (.failExc10 3 0 5 0x1b5d1382 (.failContra10 3 1 4 0x4cd30a)))))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 6 2 (.triStar 5 2 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 8 0x5984883cd286 (.failContra10 2 1 5 0x194ce2c3)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c23_g1_ok :
    ∃ ts, checkModelList modelsShard4_c23_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x6d8248143 (.failContra10 2 1 6 0x65730a1c6)))),
    (.triStar 5 2 (.triStar 2 1 (.triStar 4 1 (.triStar 6 1 (.triStar 2 2 (.triStar 5 1 (.failExc10 3 0 9 0x1b59564840c28e (.failContra10 3 1 6 0x5d4449184)))))))),
    (.triStar 7 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x166d8211386 (.failContra10 2 1 7 0x1948d24c283)))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 3 2 (.triStar 5 1 (.triStar 7 0 (.triStar 6 1 (.triStar 4 0 (.triStar 6 0 (.triStar 6 2 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x688609103 (.erase10 2 1 10 18 2 7 0x1748c2ca1c6 (.erase10 2 2 13 20 0 8 0x55958f39050d (.erase10 2 2 13 20 3 9 0x156565113d038d (.erase10 2 2 13 21 0 9 0x196d55113903cd (.erase10 2 2 13 21 3 8 0x51b59544f38d (.triStar 21 1 (.erase10 2 2 14 20 1 7 0x1551140f38d (.erase10 2 2 15 25 1 5 0x1950f38d (.failExc10 3 0 5 0x1b64f342 (.failContra10 3 1 5 0x132d2284))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c23_g2_ok :
    ∃ ts, checkModelList modelsShard4_c23_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1649920f347 (.failContra10 2 1 6 0x69338b185))))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 3 1 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 9 0x1755848b28834f (.failContra10 2 1 6 0x64e1c6143))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 7 1 (.triStar 4 0 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 6 0x6c9608143 (.failContra10 2 2 9 0x1a4d650e44f350)))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 6 2 (.triStar 4 1 (.triStar 7 1 (.triStar 5 1 (.triStar 6 1 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x65730b185 (.erase10 2 2 13 18 0 8 0x69448e34f4d1 (.erase10 2 2 13 19 0 7 0x1a49044f4cd (.erase10 2 2 13 20 0 4 0x51348d (.erase10 2 2 13 20 3 7 0xe5924544cd (.erase10 2 2 13 22 3 7 0x1648e44f50d (.erase10 2 2 14 18 3 7 0xe4944d13cd (.erase10 2 2 14 20 0 5 0x1245438d (.erase10 2 2 14 20 3 4 0x51138d (.triStar 20 1 (.erase10 2 2 14 22 3 5 0x1241638d (.failExc10 3 0 5 0x1940e582 (.failContra10 3 1 6 0x611509144))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c23_g3_ok :
    ∃ ts, checkModelList modelsShard4_c23_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.triStar 7 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 6 0x65730b185 (.failContra10 2 2 9 0x136954913d038d))))))),
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x616288103 (.failContra10 2 1 6 0x65230b185)))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 4 2 (.triStar 6 2 (.triStar 4 1 (.triStar 5 1 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 1 6 0x6114ca143 (.erase10 2 0 8 18 1 9 0x1759b48e40c2c8 (.erase10 2 0 8 18 3 9 0x176d948c40e2c8 (.triStar 18 2 (.triStar 8 2 (.erase10 2 0 8 22 3 7 0x1958c40b488 (.erase10 2 0 8 25 3 7 0x1959238c2c8 (.erase10 2 0 11 22 3 7 0x1959038c2c8 (.erase10 2 0 11 23 1 7 0xc4175922c8 (.erase10 2 0 11 23 3 8 0x6d758e40c2c8 (.triStar 11 2 (.triStar 23 2 (.erase10 2 0 12 23 3 6 0x5ce40c2c8 (.failExc10 3 0 5 0x1758c206 (.failContra10 3 1 5 0x1b4902c2))))))))))))))))))))))),
    (.triStar 6 2 (.triStar 7 2 (.triStar 5 0 (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 5 0x1a5c9203 (.failContra10 2 1 5 0x1648c2c6))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c23_g4_ok :
    ∃ ts, checkModelList modelsShard4_c23_g4 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 7 2 (.triStar 7 1 (.failExc10 2 0 7 0x1648f288346 (.failContra10 2 1 6 0x69538b143)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c23` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c23_ok :
    ∃ ts, checkModelList modelsShard4_c23 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c23_g0_ok) certsShard4_c23_g1_ok) certsShard4_c23_g2_ok) certsShard4_c23_g3_ok) certsShard4_c23_g4_ok

private theorem certsShard4_c24_g0_ok :
    ∃ ts, checkModelList modelsShard4_c24_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 5 0x1b649203 (.failContra10 2 1 6 0x61230b1c6))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 4 1 (.triStar 6 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x48b58c1c6 (.erase10 2 2 13 19 0 8 0x51a5d03d14cd (.erase10 2 2 13 20 0 9 0x155d44ce4503cd (.erase10 2 2 13 20 1 7 0x1a51339140d (.erase10 2 2 13 21 0 4 0x5544cd (.erase10 2 2 13 23 1 7 0x144d73913cd (.erase10 2 2 14 19 1 7 0x1a51044e4cd (.erase10 2 2 14 19 3 6 0x3ce5574cd (.triStar 19 0 (.erase10 2 2 14 20 3 7 0x1045751338d (.erase10 2 2 14 21 0 6 0x3d755438d (.erase10 2 2 15 19 3 6 0x4d044f38d (.erase10 2 2 15 20 0 5 0x144cf38d (.erase10 2 2 15 20 3 4 0x50f38d (.triStar 20 1 (.erase10 2 2 15 21 3 5 0x1a54f38d (.erase10 2 2 17 21 1 5 0x1551138d (.erase10 2 2 17 21 3 4 0x5513cd (.triStar 17 0 (.failExc10 3 0 5 0x1a5cf342 (.failContra10 3 1 7 0x1254b38a207))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 6 2 (.triStar 7 2 (.triStar 2 1 (.triStar 3 1 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 5 2 (.failExc10 2 2 6 0x51340c244 (.erase10 2 1 10 21 3 5 0x1854b283 (.triStar 21 0 (.failExc10 3 2 6 0x61440b284 (.erase10 3 1 9 18 0 6 0x5d23094c2 (.erase10 3 1 9 18 2 7 0x1748d309182 (.erase10 3 1 9 23 3 4 0x5d2246 (.triStar 23 0 (.failExc10 4 0 7 0x1961344f30b (.failContra10 4 1 6 0x5102891c6)))))))))))))))))))),
    (.triStar 4 0 (.triStar 3 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.triStar 4 1 (.failExc10 2 1 6 0x61230b1c6 (.failContra10 2 2 9 0x1751a54d40f391))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c24_g1_ok :
    ∃ ts, checkModelList modelsShard4_c24_g1 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.triStar 7 1 (.triStar 5 1 (.failExc10 2 1 6 0x61230b1c6 (.failContra10 2 2 7 0x1551338f351)))))))),
    (.triStar 5 0 (.triStar 7 2 (.triStar 4 2 (.triStar 6 0 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 7 0x166d8210386 (.failContra10 2 1 5 0x17491283)))))))),
    (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 7 0x186cf2c8346 (.failContra10 2 1 6 0x48e1c5103)))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 2 0 (.triStar 6 1 (.triStar 6 2 (.triStar 7 1 (.triStar 7 0 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 1 6 0x61230b1c5 (.erase10 2 2 13 20 3 6 0x55439134f (.erase10 2 2 13 21 0 6 0x55140e3cd (.erase10 2 2 13 21 3 5 0x155113cd (.erase10 2 2 13 26 0 7 0x1a5103d138d (.erase10 2 2 13 26 3 5 0x1a3d444d (.triStar 13 1 (.erase10 2 2 14 19 0 7 0x135103d138d (.erase10 2 2 14 19 3 5 0x1545338d (.triStar 19 1 (.failExc10 3 0 5 0x1a590382 (.failContra10 3 1 7 0x1764b291245)))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c24_g2_ok :
    ∃ ts, checkModelList modelsShard4_c24_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x166122cf346 (.failContra10 2 1 6 0x6553891c5)))))),
    (.triStar 6 2 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 8 0x59848b211387 (.erase10 2 1 9 19 2 7 0x194cd309183 (.failExc10 4 0 6 0x65640d1c5 (.failContra10 4 1 8 0x5135c93cb28c)))))))))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x616288103 (.failContra10 2 1 6 0x65530b1c5)))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 2 1 (.failExc10 3 0 7 0x1648f211305 (.failContra10 3 1 6 0x6d01c6102)))))
  ], by decide +kernel⟩

private theorem certsShard4_c24_g3_ok :
    ∃ ts, checkModelList modelsShard4_c24_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 7 0x1b6152ca203 (.failContra10 2 1 6 0x64c1c6144))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x615289203 (.failContra10 2 1 6 0x64c1c6144))))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 7 0 (.triStar 4 0 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 8 0x5976ce308406 (.failContra10 2 1 5 0x18491283)))))))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 6 2 (.triStar 7 0 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 7 0x16612210386 (.erase10 2 2 13 20 0 6 0x5d43cd247 (.erase10 2 2 15 20 3 6 0x50f3491c3 (.failExc10 3 0 6 0x69840d1c5 (.failContra10 3 1 7 0x1b50f30b244)))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c24_g4_ok :
    ∃ ts, checkModelList modelsShard4_c24_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 7 0x162184523c5 (.failContra10 2 1 6 0x65540b183)))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.triStar 7 0 (.triStar 5 0 (.failExc10 2 0 6 0x656248103 (.failContra10 2 2 7 0x175543d134e)))))))),
    (.triStar 3 0 (.triStar 6 0 (.triStar 7 1 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x657248144 (.failContra10 2 2 9 0x1651b4ce35140f))))))),
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 1 6 0x5d3309183 (.failContra10 2 2 6 0x694450144))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c24` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c24_ok :
    ∃ ts, checkModelList modelsShard4_c24 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c24_g0_ok) certsShard4_c24_g1_ok) certsShard4_c24_g2_ok) certsShard4_c24_g3_ok) certsShard4_c24_g4_ok

end ClassicalSchur.TriangleRamseyFour62
