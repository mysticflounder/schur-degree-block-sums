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
# Mode-1 refutation certificates, shard 3, part 8 (chunks 20 to 21, 64 models, 314 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c20_g0_ok :
    ∃ ts, checkModelList modelsShard3_c20_g0 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x4d23c9206 (.failContra10 2 1 7 0x1759438b285))))),
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x1449344e246 (.failContra10 2 1 6 0x5d634a1c3))))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g1_ok :
    ∃ ts, checkModelList modelsShard3_c20_g1 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 7 0x1961740f388)))),
    (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x59430b1c6)))),
    (.triStar 4 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x1961740f388)))),
    (.triStar 5 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x59430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g2_ok :
    ∃ ts, checkModelList modelsShard3_c20_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.triStar 8 0 (.failExc10 2 1 6 0x59538c185 (.failContra10 2 2 7 0x1961744d284))))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 7 0x1a61744f388))))),
    (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x59430b1c6)))),
    (.triStar 3 0 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 1 6 0x59538c185 (.failContra10 2 2 7 0x1961744d284)))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g3_ok :
    ∃ ts, checkModelList modelsShard3_c20_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 1 (.triStar 7 1 (.failExc10 2 0 6 0x4894ca143 (.failContra10 2 2 7 0x185d140f388))))),
    (.triStar 8 0 (.triStar 4 2 (.triStar 3 0 (.triStar 7 0 (.triStar 5 0 (.failExc10 2 0 6 0x4894ca143 (.failContra10 2 1 5 0x1654d306))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 8 1 (.triStar 6 1 (.triStar 8 2 (.failExc10 3 0 7 0x1849a40d247 (.failContra10 3 2 6 0x5943cc142)))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g4_ok :
    ∃ ts, checkModelList modelsShard3_c20_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 8 0 (.failExc10 2 1 6 0x61734a1c3 (.failContra10 2 2 6 0x69940f144)))),
    (.triStar 3 1 (.triStar 6 2 (.triStar 4 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 7 1 (.triStar 6 2 (.triStar 4 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 8 0x6985d03d1388))))),
    (.triStar 6 2 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1a61744f388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g5_ok :
    ∃ ts, checkModelList modelsShard3_c20_g5 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1869744f388))))),
    (.triStar 6 1 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 2 7 0x1961744d284))))),
    (.triStar 6 2 (.triStar 5 0 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x54c58d1c5 (.failContra10 2 2 4 0x6103c8)))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1961740f388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g6_ok :
    ∃ ts, checkModelList modelsShard3_c20_g6 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 4 0 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 5 0x18651388)))))),
    (.triStar 5 0 (.triStar 6 2 (.triStar 8 0 (.triStar 7 0 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 5 0x1654d305 (.failContra10 2 2 6 0x61744f408)))))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x186573d0388))))),
    (.triStar 7 1 (.triStar 4 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 2 7 0x1961744d2c3)))))
  ], by decide +kernel⟩

private theorem certsShard3_c20_g7_ok :
    ∃ ts, checkModelList modelsShard3_c20_g7 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1449344e245 (.failContra10 2 1 6 0x5d634a1c3))))),
    (.triStar 6 1 (.triStar 6 2 (.triStar 7 0 (.triStar 8 0 (.triStar 4 0 (.failExc10 2 0 6 0x5122c9103 (.failContra10 2 1 5 0x1654d305))))))),
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x59534c1c5)))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 2 7 0x185da40d2c3)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c20` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c20_ok :
    ∃ ts, checkModelList modelsShard3_c20 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c20_g0_ok) certsShard3_c20_g1_ok) certsShard3_c20_g2_ok) certsShard3_c20_g3_ok) certsShard3_c20_g4_ok) certsShard3_c20_g5_ok) certsShard3_c20_g6_ok) certsShard3_c20_g7_ok

private theorem certsShard3_c21_g0_ok :
    ∃ ts, checkModelList modelsShard3_c21_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 9 0x145524d138c245 (.failContra10 2 2 6 0x69940f103))),
    (.triStar 6 1 (.triStar 6 2 (.triStar 8 2 (.failExc10 2 0 7 0x1551340d247 (.failContra10 2 1 6 0x5d644b143))))),
    (.triStar 6 1 (.triStar 6 2 (.triStar 4 1 (.triStar 8 2 (.failExc10 2 0 6 0x51240d247 (.failContra10 2 1 6 0x58b5d1143)))))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1551330b287))))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g1_ok :
    ∃ ts, checkModelList modelsShard3_c21_g1 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 3 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x1551330b287)))),
    (.triStar 7 2 (.failExc10 2 0 9 0x1551348f30a248 (.failContra10 2 1 6 0x5d638b183))),
    (.triStar 5 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 4 2 (.triStar 8 2 (.failExc10 2 0 6 0x4ca489103 (.failContra10 2 1 4 0x5542c7))))))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g2_ok :
    ∃ ts, checkModelList modelsShard3_c21_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x185d940f388))))),
    (.triStar 5 1 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 7 0x196984113c8))))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 7 0x185d940f388))))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g3_ok :
    ∃ ts, checkModelList modelsShard3_c21_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 8 0x5da6513903c8))))),
    (.triStar 8 0 (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 7 0x155123cc248 (.failContra10 2 1 6 0x5d638a1c3))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 3 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x185d940f388))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 9 0x1769864e4503c8)))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g4_ok :
    ∃ ts, checkModelList modelsShard3_c21_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cc248 (.failContra10 2 1 6 0x58e1c6143)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.triStar 3 1 (.failExc10 2 0 6 0x55324f308 (.failContra10 2 1 6 0x58e1c6143)))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 4 2 (.triStar 7 0 (.triStar 8 1 (.triStar 7 1 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 2 7 0x176513ce408)))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 8 0x5d96113903c8)))))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g5_ok :
    ∃ ts, checkModelList modelsShard3_c21_g5 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cc248 (.failContra10 2 1 6 0x5d638a1c6))))),
    (.triStar 6 1 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 8 0x51254e2d1247 (.failContra10 2 2 6 0x69940f144))))),
    (.triStar 7 0 (.triStar 7 1 (.triStar 4 0 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 7 0x1961a4503c8))))),
    (.triStar 6 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 6 0x59538b1c3))))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g6_ok :
    ∃ ts, checkModelList modelsShard3_c21_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 7 0x185d940f388)))),
    (.triStar 7 0 (.triStar 6 1 (.triStar 3 1 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 5 0x195d13c8))))))),
    (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 6 0x5d538a1c6)))),
    (.triStar 6 1 (.triStar 2 1 (.triStar 5 1 (.triStar 4 1 (.triStar 4 2 (.triStar 6 2 (.triStar 8 2 (.failExc10 3 0 9 0x174d649038d309 (.failContra10 3 1 6 0x511185102)))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c21_g7_ok :
    ∃ ts, checkModelList modelsShard3_c21_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 7 0x185d940f388)))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 1 6 0x54d58c185 (.failContra10 2 2 8 0x6985cf450388))))),
    (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 6 0x59538a1c6)))),
    (.triStar 4 1 (.triStar 5 2 (.failExc10 3 1 6 0x61444b182 (.failContra10 3 2 6 0x6553ca207))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c21` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c21_ok :
    ∃ ts, checkModelList modelsShard3_c21 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c21_g0_ok) certsShard3_c21_g1_ok) certsShard3_c21_g2_ok) certsShard3_c21_g3_ok) certsShard3_c21_g4_ok) certsShard3_c21_g5_ok) certsShard3_c21_g6_ok) certsShard3_c21_g7_ok

end ClassicalSchur.TriangleRamseyFour62
