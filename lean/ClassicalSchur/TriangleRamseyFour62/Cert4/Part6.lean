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
# Mode-1 refutation certificates, shard 4, part 6 (chunks 18 to 21, 51 models, 589 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c18_g0_ok :
    ∃ ts, checkModelList modelsShard4_c18_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 5 1 (.triStar 4 0 (.triStar 4 1 (.triStar 3 1 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.splitExc 2 (.erase10 2 1 11 18 3 5 0x1948b285 (.triStar 18 0 (.erase10 2 2 13 19 1 9 0x136155113903cd (.erase10 2 2 13 19 3 9 0xe40f6145536cd (.erase10 2 2 13 20 3 7 0x185543903cd (.erase10 2 2 13 24 3 4 0x6154cd (.erase10 2 2 14 19 1 8 0x40f6146d338d (.erase10 2 2 14 20 1 7 0x1360f41438d (.erase10 2 2 14 20 3 6 0x39855b50d (.triStar 14 0 (.erase10 2 2 14 21 3 5 0x1551338d (.triStar 21 0 (.erase10 2 2 17 20 0 5 0x144d138d (.erase10 2 2 17 20 3 4 0x51140e (.failExc10 3 1 6 0x68e2c7184 (.failContra10 3 2 6 0x509450308)))))))))))))))) (.erase10 2 2 13 19 1 9 0x136155113903cd (.erase10 2 2 13 19 3 9 0xe40f6145536cd (.triStar 13 0 (.erase10 2 2 13 20 3 7 0x185543903cd (.triStar 13 1 (.erase10 2 2 13 24 3 4 0x6154cd (.erase10 2 2 14 19 1 8 0x40f6146d338d (.erase10 2 2 14 20 1 7 0x1360f41438d (.erase10 2 2 14 20 3 6 0x39855b50d (.triStar 14 0 (.erase10 2 2 14 21 3 5 0x1551338d (.triStar 21 0 (.erase10 2 2 15 19 0 5 0x144cf38d (.erase10 2 2 15 19 1 5 0x134143ce (.erase10 2 2 15 21 1 5 0x154cf38d (.erase10 2 2 16 21 3 6 0x55140f38d (.erase10 2 2 17 19 3 6 0x4d140f38d (.triStar 19 1 (.erase10 2 2 17 20 0 5 0x144d138d (.erase10 2 2 17 20 3 4 0x51140e (.failExc10 3 2 6 0x509450308 (.erase10 3 1 7 18 3 5 0x1a48e1c4 (.failExc10 4 0 5 0x142d5402 (.failContra10 4 2 6 0x48844e287)))))))))))))))))))))))) (.erase10 2 0 9 26 2 7 0x1c689207103 (.erase10 2 1 10 22 2 7 0x1958c2ca185 (.erase10 2 1 10 22 3 4 0x656286 (.triStar 10 0 (.erase10 2 1 11 18 3 5 0x1948b285 (.triStar 11 0 (.triStar 18 0 (.erase10 2 1 12 25 3 6 0x64c2ca185 (.triStar 25 0 (.failExc10 6 2 7 0xc1d355a2d6 (.erase10 6 0 9 18 3 6 0x48e289144 (.triStar 18 1 (.erase10 6 0 10 23 1 5 0x1748a244 (.failExc10 5 2 6 0x60f5d2289 (.erase10 5 1 8 21 0 6 0x6d5388342 (.erase10 5 1 8 21 2 7 0x1b54e20d102 (.erase10 5 1 13 28 2 6 0x715348102 (.erase10 5 1 13 28 3 5 0x1c54d202 (.triStar 13 0 (.failExc10 4 2 7 0x1c4912881ce (.erase10 4 0 11 20 2 7 0x1551034b182 (.erase10 4 0 11 20 3 4 0x5542c2 (.triStar 11 1 (.erase10 4 0 16 21 3 6 0x55034b182 (.triStar 21 1 (.erase10 5 1 14 21 3 4 0x54e204 (.triStar 21 0 (.failExc10 3 1 6 0x68e2c7184 (.erase10 3 2 8 20 3 8 0x5d651140c248 (.erase10 3 2 8 22 3 5 0x16254408 (.triStar 22 1 (.erase10 2 0 9 26 3 4 0x689203 (.triStar 26 1 (.failContra10 3 2 5 0x1341c248)))))))))))))))))))))))))))))))))) (.erase10 2 1 11 18 3 5 0x1948b285 (.triStar 18 0 (.erase10 2 2 13 19 1 9 0x136155113903cd (.erase10 2 2 13 19 3 9 0xe40f6145536cd (.erase10 2 2 13 20 3 7 0x185543903cd (.erase10 2 2 13 24 3 4 0x6154cd (.erase10 2 2 14 19 1 8 0x40f6146d338d (.erase10 2 2 14 20 1 7 0x1360f41438d (.erase10 2 2 14 20 3 6 0x39855b50d (.triStar 14 0 (.erase10 2 2 14 21 3 5 0x1551338d (.triStar 21 0 (.erase10 2 2 17 20 0 5 0x144d138d (.erase10 2 2 17 20 3 4 0x51140e (.failExc10 3 1 6 0x68e2c7184 (.failContra10 3 2 6 0x509450308)))))))))))))))) (.erase10 2 1 11 18 3 5 0x1948b285 (.triStar 18 0 (.erase10 2 2 13 19 1 9 0x136155113903cd (.erase10 2 2 13 19 3 9 0xe40f6145536cd (.erase10 2 2 13 20 3 7 0x185543903cd (.erase10 2 2 13 24 3 4 0x6154cd (.erase10 2 2 14 19 1 8 0x40f6146d338d (.erase10 2 2 14 20 1 7 0x1360f41438d (.erase10 2 2 14 20 3 6 0x39855b50d (.triStar 14 0 (.erase10 2 2 14 21 3 5 0x1551338d (.triStar 21 0 (.erase10 2 2 17 20 0 5 0x144d138d (.erase10 2 2 17 20 3 4 0x51140e (.failExc10 3 1 6 0x68e2c7184 (.failContra10 3 2 6 0x509450308)))))))))))))))))))))))))))))))),
    (.triStar 6 0 (.triStar 5 1 (.failExc10 4 1 9 0x1561370f1cc245 (.failContra10 4 2 8 0x699591388283)))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 6 0 (.triStar 3 2 (.failExc10 2 0 8 0x61648d2873c5 (.failContra10 2 2 7 0x1c5d340c243)))))),
    (.triStar 5 2 (.triStar 4 0 (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x16687392445 (.failContra10 2 1 6 0x65328d303)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c18_g1_ok :
    ∃ ts, checkModelList modelsShard4_c18_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x65858a1cf345 (.failContra10 2 2 7 0x146d7250303)))))),
    (.triStar 6 1 (.failExc10 2 0 9 0x1a59c6111ce2c5 (.failContra10 2 2 6 0x5d440f103))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x6c7608103 (.failContra10 2 1 8 0x49a4cb30a246))))),
    (.triStar 6 1 (.triStar 5 1 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1749a1cf346 (.failContra10 2 2 7 0x831c554604))))))
  ], by decide +kernel⟩

private theorem certsShard4_c18_g2_ok :
    ∃ ts, checkModelList modelsShard4_c18_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 0 (.triStar 6 0 (.triStar 2 1 (.failExc10 3 0 6 0x6d83cd185 (.failContra10 3 2 6 0x5d5210304)))))),
    (.triStar 6 0 (.triStar 5 0 (.triStar 2 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 3 1 8 0x55268d3081c6 (.failContra10 3 2 8 0x4dc50a40f244))))))),
    (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 6 0x2d3656283 (.failContra10 2 2 6 0x55440c204)))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x1671928f346 (.failContra10 2 1 6 0x69238b144))))))
  ], by decide +kernel⟩

private theorem certsShard4_c18_g3_ok :
    ∃ ts, checkModelList modelsShard4_c18_g3 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 6 0 (.failExc10 3 0 9 0x184db58738c406 (.failContra10 3 2 8 0x51a54f34b204)))),
    (.triStar 4 1 (.triStar 2 0 (.triStar 4 0 (.failExc10 3 0 9 0x1b6985ce2d0302 (.failContra10 3 2 8 0x4d650d1cf246)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c18` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c18_ok :
    ∃ ts, checkModelList modelsShard4_c18 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c18_g0_ok) certsShard4_c18_g1_ok) certsShard4_c18_g2_ok) certsShard4_c18_g3_ok

private theorem certsShard4_c19_g0_ok :
    ∃ ts, checkModelList modelsShard4_c19_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x4ce185103 (.failContra10 2 2 8 0x515591210309)))))))),
    (.triStar 6 0 (.triStar 2 0 (.failExc10 3 0 9 0x1b61668e40c2c2 (.failContra10 3 1 7 0x9497219545)))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 6 1 (.triStar 5 1 (.failExc10 2 1 6 0x655388185 (.failContra10 2 2 7 0x136d1250303)))))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 8 0x61648e287446 (.failContra10 2 1 7 0x1a65334c2c3))))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g1_ok :
    ∃ ts, checkModelList modelsShard4_c19_g1 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 1 (.triStar 6 1 (.triStar 2 2 (.failExc10 3 0 6 0x6d744f305 (.failContra10 3 1 6 0x71240b184)))))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 8 0x2891d7719543 (.failContra10 2 1 6 0x69830b144)))))),
    (.triStar 6 0 (.triStar 5 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x2597161c3 (.failContra10 2 1 6 0x69230b144)))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 1 6 0x6514c9103 (.failContra10 2 2 8 0x51558d3ca206)))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g2_ok :
    ∃ ts, checkModelList modelsShard4_c19_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 0 (.triStar 2 2 (.failExc10 3 1 8 0x51c5ca3cc204 (.failContra10 3 2 7 0xb49825a4c2))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 8 0x6563074913c5 (.failContra10 2 2 6 0x35b5d3204)))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x48b58c185 (.erase10 2 2 13 19 0 10 0x5156d740e3d14cd (.erase10 2 2 13 20 0 8 0x38f3556d44d7 (.erase10 2 2 13 20 1 7 0x146d03d344d (.erase10 2 2 13 21 0 4 0x5544cd (.erase10 2 2 13 21 1 9 0x145574d03913cd (.erase10 2 2 13 23 1 7 0x144d73913cd (.erase10 2 2 14 19 1 8 0x51b40f4d138d (.erase10 2 2 14 19 3 6 0x3ce5574cd (.triStar 19 0 (.erase10 2 2 14 20 3 7 0x105d445338d (.erase10 2 2 14 21 0 6 0x3d755438d (.erase10 2 2 15 19 3 6 0x4d044f38d (.erase10 2 2 15 20 0 5 0x144cf38d (.erase10 2 2 15 20 3 4 0x50f38d (.triStar 20 1 (.erase10 2 2 15 21 3 5 0x1b54f38d (.erase10 2 2 17 21 1 5 0x1551138d (.erase10 2 2 17 21 3 4 0x5513cd (.triStar 17 0 (.failExc10 3 0 5 0x1b5cf342 (.failContra10 3 1 7 0x1254b3891c6)))))))))))))))))))))))))))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 5 1 8 0x71b5893883c2 (.failContra10 5 2 9 0x135d465028d304))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g3_ok :
    ∃ ts, checkModelList modelsShard4_c19_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.failExc10 2 0 7 0x1c64f287345 (.failContra10 2 2 7 0x1b611254303)))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x177191d0385 (.failContra10 2 1 8 0x55a48a44b243))))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1c65754a2481c3 (.failContra10 2 1 6 0x69830b185))),
    (.triStar 4 0 (.triStar 6 0 (.triStar 3 2 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 1 8 0x4996ce2ca206 (.failContra10 2 2 8 0x55750c251403)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g4_ok :
    ∃ ts, checkModelList modelsShard4_c19_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 6 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 7 0x177191d0385 (.failContra10 2 2 8 0x4db50f34a206)))))),
    (.triStar 3 2 (.triStar 5 0 (.failExc10 2 0 9 0x1665c4901ce305 (.failContra10 2 1 8 0x6984ca44b244)))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 7 0x1a5ca207243 (.failContra10 2 1 6 0x4d230b184))))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 7 0x1c6512c7386 (.failContra10 2 1 9 0x166944c834c245))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g5_ok :
    ∃ ts, checkModelList modelsShard4_c19_g5 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x1a6571d0385 (.failContra10 2 1 9 0x136d648a44b244)))),
    (.triStar 4 1 (.triStar 5 0 (.triStar 6 2 (.failExc10 2 0 8 0x61258e307405 (.failContra10 2 2 7 0x174cb3db206))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x1c1d24583c4 (.failContra10 2 2 7 0x1550e349203)))))),
    (.triStar 6 2 (.triStar 2 1 (.failExc10 5 0 8 0x5524ca3892c4 (.failContra10 5 1 9 0x165176501cf202))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g6_ok :
    ∃ ts, checkModelList modelsShard4_c19_g6 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 2 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 1 6 0x6d338c245 (.failContra10 2 2 6 0x5d5450103)))))),
    (.failExc10 3 1 9 0x15498291259205 (.failContra10 3 2 9 0x144dc58f34c1c4)),
    (.failExc10 3 0 9 0x1955b60b1d0386 (.failContra10 3 1 9 0x1c513211296245)),
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 8 0x65c5ca2481c3 (.failContra10 2 1 6 0x4d230b185)))))
  ], by decide +kernel⟩

private theorem certsShard4_c19_g7_ok :
    ∃ ts, checkModelList modelsShard4_c19_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 8 0x69764b1cf344 (.failContra10 2 1 8 0x4db58c28e205))))))),
    (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 9 0x1761a48b1cf345 (.failContra10 2 2 7 0x14551409206)))),
    (.triStar 3 2 (.triStar 6 0 (.triStar 4 1 (.failExc10 2 0 8 0x34771858f485 (.failContra10 2 1 7 0x1a65338c284))))),
    (.triStar 5 1 (.triStar 4 1 (.triStar 3 0 (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 7 0x1858d2d23c5 (.failContra10 2 2 6 0x6d3290246)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c19` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c19_ok :
    ∃ ts, checkModelList modelsShard4_c19 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c19_g0_ok) certsShard4_c19_g1_ok) certsShard4_c19_g2_ok) certsShard4_c19_g3_ok) certsShard4_c19_g4_ok) certsShard4_c19_g5_ok) certsShard4_c19_g6_ok) certsShard4_c19_g7_ok

/-- Every model of `modelsShard4_c20` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c20_ok :
    ∃ ts, checkModelList modelsShard4_c20 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 2 (.triStar 2 1 (.failExc10 3 0 6 0x3596d6404 (.failContra10 3 1 7 0x145cf20b286))))),
    (.failExc10 2 1 9 0x1349b58a2512c4 (.failContra10 2 2 9 0x1551c34f318203)),
    (.triStar 3 1 (.triStar 6 1 (.triStar 5 2 (.failExc10 2 0 7 0x1c6121d0344 (.failContra10 2 2 8 0x5546ce44a245))))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 7 0x1748f1d9344 (.failContra10 2 2 7 0x1559140a246))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c21` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c21_ok :
    ∃ ts, checkModelList modelsShard4_c21 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 2 0 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.triStar 5 2 (.triStar 3 2 (.triStar 5 0 (.triStar 6 0 (.triStar 6 2 (.splitExc 2 (.erase10 2 1 7 18 0 10 0x49b6564ce34c1ca (.erase10 2 1 7 18 2 10 0x49b6564ce34c1ca (.erase10 2 1 7 19 0 9 0x126564cc38d287 (.erase10 2 1 7 19 2 9 0x126d94cd38c287 (.erase10 2 1 7 22 0 4 0x593487 (.erase10 2 1 7 22 2 9 0x126564cc38d287 (.erase10 2 1 7 25 0 7 0xe2964994c7 (.erase10 2 1 7 25 2 8 0x4994cd30e287 (.erase10 2 1 7 27 0 7 0x1b59338d287 (.erase10 2 1 7 27 2 4 0x6d6487 (.erase10 2 1 10 18 0 8 0x30e5994d2287 (.erase10 2 1 10 18 2 7 0x124d930e287 (.erase10 2 1 10 25 3 5 0x194d2287 (.triStar 25 0 (.erase10 2 1 10 27 3 5 0x1b4d2287 (.erase10 2 1 12 18 0 7 0xd4db48c287 (.erase10 2 1 12 18 2 5 0x13312287 (.erase10 2 1 12 25 3 6 0x64d38c287 (.erase10 2 1 13 18 0 4 0x48d287 (.erase10 2 1 13 18 2 6 0x48e34c287 (.erase10 2 1 13 25 0 4 0x65234a (.erase10 2 1 13 25 3 4 0x64d307 (.triStar 13 2 (.erase10 2 1 14 27 3 6 0x6ce34c287 (.triStar 14 2 (.failExc10 3 0 5 0x1b2d9302 (.failContra10 3 1 7 0x1848f4131ca))))))))))))))))))))))))))) (.splitExc 3 (.erase10 3 1 7 18 0 9 0x1269560a40f1c8 (.erase10 3 1 7 18 3 9 0x126936103ca1c8 (.triStar 18 2 (.erase10 3 1 7 21 3 7 0x1855028f1c8 (.triStar 7 0 (.erase10 2 2 11 20 3 6 0x71550b144 (.triStar 11 0 (.failContra10 3 2 5 0x17511245)))))))) (.erase10 3 2 9 22 1 7 0x17591349185 (.erase10 3 2 9 22 3 4 0x5d6245 (.triStar 9 0 (.triStar 22 0 (.erase10 3 2 13 20 1 7 0x17511349185 (.erase10 3 2 13 23 3 6 0x5d1349185 (.triStar 23 0 (.erase10 3 2 17 20 3 4 0x511345 (.triStar 20 0 (.triStar 17 0 (.erase10 2 2 11 21 3 5 0x1c5512c4 (.triStar 21 0 (.erase10 2 2 15 28 3 6 0x7113cb144 (.triStar 15 0 (.triStar 28 0 (.failExc10 5 1 8 0x1c8352716551 (.erase10 5 0 9 24 3 5 0x1850f244 (.triStar 9 2 (.triStar 24 2 (.erase10 2 0 8 23 2 6 0x697408243 (.failExc10 4 0 5 0x17551203 (.erase10 4 1 7 18 2 8 0x49460e1cb24f (.erase10 4 1 7 18 3 7 0x74993cb614 (.triStar 18 0 (.erase10 4 1 7 24 3 5 0x1838b247 (.erase10 4 1 7 25 2 7 0x1264f2c9387 (.erase10 4 1 9 25 3 5 0x193d8247 (.triStar 9 2 (.failContra10 3 0 6 0x64e30b102))))))))))))))))))))))))))))) (.erase10 3 1 7 18 0 9 0x1269560a40f1c8 (.erase10 3 1 7 18 3 9 0x126936103ca1c8 (.triStar 18 2 (.erase10 3 1 7 19 0 9 0x125584d03ca207 (.erase10 3 1 7 19 3 7 0x1349840f207 (.erase10 3 1 7 21 3 7 0x1855028f1c8 (.triStar 21 0 (.triStar 7 0 (.erase10 2 2 11 20 3 6 0x71550b144 (.erase10 3 1 8 19 3 4 0x4ca207 (.erase10 3 1 8 26 3 4 0x693207 (.triStar 26 2 (.erase10 2 0 16 23 3 4 0x5d0203 (.triStar 23 2 (.erase10 3 1 10 21 3 6 0x5503ca207 (.failExc10 4 0 5 0x154ca203 (.failContra10 4 1 6 0x50e3cb247))))))))))))))))) (.erase10 3 1 7 18 0 9 0x1269560a40f1c8 (.erase10 3 1 7 18 3 9 0x126936103ca1c8 (.triStar 18 2 (.erase10 3 1 7 21 3 7 0x1855028f1c8 (.triStar 7 0 (.erase10 2 2 11 20 3 6 0x71550b144 (.triStar 11 0 (.failContra10 3 2 5 0x17511245)))))))) (.erase10 3 1 7 18 0 9 0x1269560a40f1c8 (.erase10 3 1 7 18 3 9 0x126936103ca1c8 (.triStar 18 2 (.erase10 3 1 7 21 3 7 0x1855028f1c8 (.triStar 7 0 (.erase10 2 2 11 20 3 6 0x71550b144 (.triStar 11 0 (.failContra10 3 2 5 0x17511245))))))))) (.erase10 2 1 7 18 0 10 0x49b6564ce34c1ca (.erase10 2 1 7 18 2 10 0x49b6564ce34c1ca (.erase10 2 1 7 19 0 9 0x126564cc38d287 (.erase10 2 1 7 19 2 9 0x126d94cd38c287 (.erase10 2 1 7 22 0 4 0x593487 (.erase10 2 1 7 22 2 9 0x126564cc38d287 (.erase10 2 1 7 25 0 7 0xe2964994c7 (.erase10 2 1 7 25 2 8 0x4994cd30e287 (.erase10 2 1 7 27 0 7 0x1b59338d287 (.erase10 2 1 7 27 2 4 0x6d6487 (.erase10 2 1 10 18 0 8 0x30e5994d2287 (.erase10 2 1 10 18 2 7 0x124d930e287 (.erase10 2 1 10 25 3 5 0x194d2287 (.triStar 25 0 (.erase10 2 1 10 27 3 5 0x1b4d2287 (.erase10 2 1 12 18 0 7 0xd4db48c287 (.erase10 2 1 12 18 2 5 0x13312287 (.erase10 2 1 12 25 3 6 0x64d38c287 (.erase10 2 1 13 18 0 4 0x48d287 (.erase10 2 1 13 18 2 6 0x48e34c287 (.erase10 2 1 13 25 0 4 0x65234a (.erase10 2 1 13 25 3 4 0x64d307 (.triStar 13 2 (.erase10 2 1 14 27 3 6 0x6ce34c287 (.triStar 14 2 (.failExc10 3 0 5 0x1b2d9302 (.failContra10 3 1 7 0x1848f4131ca))))))))))))))))))))))))))) (.erase10 2 1 7 18 0 10 0x49b6564ce34c1ca (.erase10 2 1 7 18 2 10 0x49b6564ce34c1ca (.erase10 2 1 7 19 0 9 0x126564cc38d287 (.erase10 2 1 7 19 2 9 0x126d94cd38c287 (.erase10 2 1 7 22 0 4 0x593487 (.erase10 2 1 7 22 2 9 0x126564cc38d287 (.erase10 2 1 7 25 0 7 0xe2964994c7 (.erase10 2 1 7 25 2 8 0x4994cd30e287 (.erase10 2 1 7 27 0 7 0x1b59338d287 (.erase10 2 1 7 27 2 4 0x6d6487 (.erase10 2 1 10 18 0 8 0x30e5994d2287 (.erase10 2 1 10 18 2 7 0x124d930e287 (.erase10 2 1 10 25 3 5 0x194d2287 (.triStar 25 0 (.erase10 2 1 10 27 3 5 0x1b4d2287 (.erase10 2 1 12 18 0 7 0xd4db48c287 (.erase10 2 1 12 18 2 5 0x13312287 (.erase10 2 1 12 25 3 6 0x64d38c287 (.erase10 2 1 13 18 0 4 0x48d287 (.erase10 2 1 13 18 2 6 0x48e34c287 (.erase10 2 1 13 25 0 4 0x65234a (.erase10 2 1 13 25 3 4 0x64d307 (.triStar 13 2 (.erase10 2 1 14 27 3 6 0x6ce34c287 (.triStar 14 2 (.failExc10 3 0 5 0x1b2d9302 (.failContra10 3 1 7 0x1848f4131ca))))))))))))))))))))))))))) (.erase10 2 1 7 18 0 10 0x49b6564ce34c1ca (.erase10 2 1 7 18 2 10 0x49b6564ce34c1ca (.erase10 2 1 7 19 0 9 0x126564cc38d287 (.erase10 2 1 7 19 2 9 0x126d94cd38c287 (.erase10 2 1 7 22 0 4 0x593487 (.erase10 2 1 7 22 2 9 0x126564cc38d287 (.erase10 2 1 7 25 0 7 0xe2964994c7 (.erase10 2 1 7 25 2 8 0x4994cd30e287 (.erase10 2 1 7 27 0 7 0x1b59338d287 (.erase10 2 1 7 27 2 4 0x6d6487 (.erase10 2 1 10 18 0 8 0x30e5994d2287 (.erase10 2 1 10 18 2 7 0x124d930e287 (.erase10 2 1 10 25 3 5 0x194d2287 (.triStar 25 0 (.erase10 2 1 10 27 3 5 0x1b4d2287 (.erase10 2 1 12 18 0 7 0xd4db48c287 (.erase10 2 1 12 18 2 5 0x13312287 (.erase10 2 1 12 25 3 6 0x64d38c287 (.erase10 2 1 13 18 0 4 0x48d287 (.erase10 2 1 13 18 2 6 0x48e34c287 (.erase10 2 1 13 25 0 4 0x65234a (.erase10 2 1 13 25 3 4 0x64d307 (.triStar 13 2 (.erase10 2 1 14 27 3 6 0x6ce34c287 (.triStar 14 2 (.failExc10 3 0 5 0x1b2d9302 (.failContra10 3 1 7 0x1848f4131ca)))))))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

end ClassicalSchur.TriangleRamseyFour62
