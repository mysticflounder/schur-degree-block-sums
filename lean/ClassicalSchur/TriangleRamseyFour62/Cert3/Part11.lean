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
# Mode-1 refutation certificates, shard 3, part 11 (chunks 26 to 27, 64 models, 313 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c26_g0_ok :
    ∃ ts, checkModelList modelsShard3_c26_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 7 0x1551638d2c6))))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 7 0x1349530b247 (.failContra10 2 1 6 0x58d206143)))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x5d538d306))))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 7 0x1655738d306)))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g1_ok :
    ∃ ts, checkModelList modelsShard3_c26_g1 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 7 0x1349534b248 (.failContra10 2 2 6 0x69940f144)))),
    (.triStar 5 2 (.triStar 2 0 (.failExc10 3 0 6 0x6153cc1c2 (.failContra10 3 1 6 0x5122c9206)))),
    (.triStar 5 2 (.triStar 8 2 (.triStar 2 0 (.triStar 4 0 (.triStar 3 0 (.failExc10 2 2 6 0x69844f207 (.erase10 2 1 12 21 2 7 0x1654e34c185 (.failExc10 3 0 6 0x61644d202 (.failContra10 3 1 8 0x55448c38a247))))))))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 5 0x144ca243 (.failContra10 2 1 6 0x5d538c185)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g2_ok :
    ∃ ts, checkModelList modelsShard3_c26_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x5d538c185 (.failContra10 2 2 6 0x69844f207)))),
    (.triStar 5 0 (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x5122c9103 (.failContra10 2 2 4 0x6103c7))))),
    (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 2 6 0x69844f207)))),
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d23c91c5 (.failContra10 2 1 6 0x59534a204))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g3_ok :
    ∃ ts, checkModelList modelsShard3_c26_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 1 9 0x185d654e30b287 (.failContra10 2 2 6 0x69940f103))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 7 0x1551738c2c6))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 7 0x1655438d2c6))))),
    (.triStar 6 0 (.triStar 3 1 (.failExc10 2 1 6 0x59534c203 (.failContra10 2 2 7 0x1961744e284))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g4_ok :
    ∃ ts, checkModelList modelsShard3_c26_g4 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 0 (.triStar 8 1 (.triStar 4 2 (.triStar 5 1 (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 7 0x155162ce306))))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 7 0x145572ce306))))),
    (.triStar 4 0 (.triStar 8 2 (.failExc10 2 1 6 0x5d638d185 (.failContra10 2 2 6 0x69844f207)))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 8 2 (.failExc10 2 1 4 0x595386 (.failContra10 2 2 6 0x69844f207)))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g5_ok :
    ∃ ts, checkModelList modelsShard3_c26_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 8 2 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x69844f207)))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.triStar 8 2 (.triStar 7 2 (.failExc10 2 1 6 0x54d5ce306 (.failContra10 2 2 6 0x69844f207))))))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 3 0 (.triStar 8 1 (.triStar 4 1 (.triStar 4 0 (.triStar 8 2 (.failExc10 2 1 5 0x1758e345 (.failContra10 2 2 4 0x6103c7))))))))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 1 6 0x59538d185 (.failContra10 2 2 6 0x69844f207))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g6_ok :
    ∃ ts, checkModelList modelsShard3_c26_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 6 1 (.triStar 4 1 (.failExc10 2 0 6 0x4d23c91c5 (.failContra10 2 2 7 0x185da40e2c3))))),
    (.triStar 2 2 (.triStar 7 1 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 2 6 0x69940f103 (.erase10 2 0 9 19 2 7 0x144d1349205 (.erase10 2 0 17 18 2 7 0x14491349205 (.failExc10 3 0 7 0x184d23cc449 (.failContra10 3 2 6 0x54a207142))))))))),
    (.triStar 5 1 (.triStar 3 0 (.failExc10 2 0 6 0x5122c9103 (.failContra10 2 2 6 0x69160f207)))),
    (.triStar 5 1 (.triStar 3 0 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 2 6 0x69844f207))))
  ], by decide +kernel⟩

private theorem certsShard3_c26_g7_ok :
    ∃ ts, checkModelList modelsShard3_c26_g7 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 3 1 6 0x5122c9205 (.failContra10 3 2 9 0x195d369044e284))),
    (.triStar 8 1 (.triStar 2 0 (.triStar 4 2 (.failExc10 3 0 6 0x61544c182 (.failContra10 3 1 7 0x1749434a247))))),
    (.triStar 8 1 (.triStar 6 2 (.failExc10 2 0 7 0x1349534c247 (.failContra10 2 1 6 0x58b206143)))),
    (.triStar 8 1 (.triStar 7 0 (.failExc10 6 1 6 0x692449102 (.failContra10 6 2 6 0x65540c143))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c26` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c26_ok :
    ∃ ts, checkModelList modelsShard3_c26 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c26_g0_ok) certsShard3_c26_g1_ok) certsShard3_c26_g2_ok) certsShard3_c26_g3_ok) certsShard3_c26_g4_ok) certsShard3_c26_g5_ok) certsShard3_c26_g6_ok) certsShard3_c26_g7_ok

private theorem certsShard3_c27_g0_ok :
    ∃ ts, checkModelList modelsShard3_c27_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 0 (.triStar 5 2 (.failExc10 2 1 7 0x185d638d2c7 (.failContra10 2 2 6 0x69940f103))))),
    (.triStar 6 0 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 7 0x144d22ca243 (.failContra10 2 1 6 0x5d638d144))))),
    (.triStar 6 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d23c91c4 (.failContra10 2 1 6 0x59530a205)))),
    (.triStar 6 0 (.triStar 8 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d2449204 (.failContra10 2 1 7 0x1759538d2c7)))))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g1_ok :
    ∃ ts, checkModelList modelsShard3_c27_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 1 6 0x5d638d185 (.failContra10 2 2 6 0x69844f207))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x59534b206 (.failContra10 2 2 7 0x1961744e284))))),
    (.triStar 4 0 (.failExc10 2 1 6 0x5d638d185 (.failContra10 2 2 6 0x69844f207))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1551348c2ca243 (.failContra10 2 1 6 0x5d638d185)))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g2_ok :
    ∃ ts, checkModelList modelsShard3_c27_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d23c91c4 (.failContra10 2 2 8 0x6176913902c3))))),
    (.triStar 2 1 (.triStar 5 1 (.triStar 5 2 (.triStar 6 1 (.triStar 4 2 (.triStar 7 2 (.failExc10 3 0 9 0x1955650e44f349 (.failContra10 3 1 6 0x69240c182)))))))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x144d244f244 (.failContra10 2 2 6 0x6992ca207))))),
    (.triStar 2 0 (.triStar 6 2 (.failExc10 3 0 6 0x6163cd1c2 (.failContra10 3 1 6 0x5122c9205))))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g3_ok :
    ∃ ts, checkModelList modelsShard3_c27_g3 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 8 2 (.triStar 4 2 (.failExc10 2 0 7 0x1349534c247 (.failContra10 2 1 6 0x5d638b143))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x144d22ca243 (.failContra10 2 1 6 0x5d638d185))))),
    (.triStar 4 2 (.triStar 8 2 (.triStar 7 2 (.triStar 5 0 (.triStar 6 0 (.failExc10 3 0 6 0x65344f185 (.failContra10 3 1 9 0x1761651038c2cd))))))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.triStar 7 0 (.triStar 4 1 (.triStar 6 1 (.triStar 3 1 (.triStar 7 1 (.failExc10 2 1 6 0x51230a248 (.failContra10 2 2 9 0x185d655140f38d)))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g4_ok :
    ∃ ts, checkModelList modelsShard3_c27_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 0 (.triStar 6 0 (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x51230a248 (.failContra10 2 2 8 0x59855138d40f))))))),
    (.triStar 3 1 (.triStar 9 2 (.failExc10 4 0 6 0x59338b202 (.failContra10 4 1 6 0x55434c143)))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 7 1 (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.failExc10 2 1 6 0x4d22ca248 (.failContra10 2 2 9 0x156165d140e34f))))))))))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247)))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g5_ok :
    ∃ ts, checkModelList modelsShard3_c27_g5 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247)))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g6_ok :
    ∃ ts, checkModelList modelsShard3_c27_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd247 (.failContra10 2 1 6 0x59538b206)))),
    (.triStar 4 1 (.triStar 6 2 (.failExc10 3 0 7 0x154d234b282 (.failContra10 3 1 6 0x58e2481c4)))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207)))
  ], by decide +kernel⟩

private theorem certsShard3_c27_g7_ok :
    ∃ ts, checkModelList modelsShard3_c27_g7 ts = true :=
  ⟨[
    (.triStar 9 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251328f347 (.failContra10 2 1 6 0x58e248183))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c27` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c27_ok :
    ∃ ts, checkModelList modelsShard3_c27 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c27_g0_ok) certsShard3_c27_g1_ok) certsShard3_c27_g2_ok) certsShard3_c27_g3_ok) certsShard3_c27_g4_ok) certsShard3_c27_g5_ok) certsShard3_c27_g6_ok) certsShard3_c27_g7_ok

end ClassicalSchur.TriangleRamseyFour62
