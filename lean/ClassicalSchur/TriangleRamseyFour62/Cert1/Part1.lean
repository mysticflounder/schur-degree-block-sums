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
# Mode-1 refutation certificates, shard 1, part 1 (chunks 3 to 4, 33 models, 245 `HTree` nodes)

Each theorem `certsShard1_cK_ok` checks the models of `modelsShard1_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard1_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard1_c3_g0_ok :
    ∃ ts, checkModelList modelsShard1_c3_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1655730b286))))),
    (.triStar 5 1 (.triStar 3 1 (.triStar 3 2 (.triStar 6 0 (.failExc10 4 0 7 0x1b55a44f306 (.failContra10 4 2 8 0x5174ce348242)))))),
    (.triStar 5 1 (.triStar 3 1 (.triStar 3 2 (.triStar 6 0 (.failExc10 4 0 6 0x51b44f306 (.failContra10 4 2 7 0x83984d2242)))))),
    (.triStar 4 2 (.triStar 2 1 (.triStar 5 0 (.triStar 5 1 (.triStar 5 2 (.triStar 4 1 (.triStar 3 1 (.triStar 6 1 (.triStar 2 2 (.triStar 3 2 (.triStar 6 0 (.failExc10 3 0 9 0x166dc5c738c290 (.erase10 3 2 11 18 3 4 0x4d22c2 (.erase10 3 2 13 18 1 6 0x48b3cd142 (.failExc10 2 0 8 0x51348a24734f (.erase10 2 2 12 26 1 7 0x1a71140c103 (.failExc10 4 0 7 0x163dc691306 (.failContra10 4 2 8 0x61454e20d242))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard1_c3_g1_ok :
    ∃ ts, checkModelList modelsShard1_c3_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 1 6 0x65a34c283 (.failContra10 2 2 6 0x71b40f144)))))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 1 5 0x85d8343 (.failContra10 2 2 6 0x6cf710144)))))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 1 7 0x1a64d308283 (.failContra10 2 2 6 0x71b40f144)))))),
    (.triStar 6 1 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 1 7 0x1a61934c283 (.failContra10 2 2 6 0x71b40f144)))))
  ], by decide +kernel⟩

private theorem certsShard1_c3_g2_ok :
    ∃ ts, checkModelList modelsShard1_c3_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 0 (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x5d530a185 (.erase10 2 2 13 25 3 9 0x1b69865140f38d (.erase10 2 2 13 26 3 8 0x40f39b61a64d (.triStar 26 1 (.erase10 2 2 13 27 1 7 0x1a65b40f38d (.erase10 2 2 13 27 3 6 0x3db60e64d (.erase10 2 2 14 24 3 6 0x61b3d038d (.erase10 2 2 14 27 3 5 0x1841b38d (.erase10 2 2 15 24 3 5 0x1b3d838d (.triStar 15 1 (.failExc10 3 0 6 0x61534a142 (.failContra10 3 1 7 0x165122c91c6)))))))))))))))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x58a5cc185 (.failContra10 2 2 10 0x6d97184503ce35a))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 2 1 (.triStar 3 0 (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x5d530a185 (.erase10 2 2 13 24 0 6 0x6d83d038d (.erase10 2 2 13 26 1 8 0x6986d13d038d (.erase10 2 2 14 25 0 8 0x61b65140f34e (.erase10 2 2 14 26 3 8 0x6996113503ce (.erase10 2 2 15 24 3 5 0x1960e34f (.erase10 2 2 16 25 0 5 0x1960e350 (.erase10 2 2 16 26 1 7 0x1a61138d3d0 (.erase10 2 2 17 25 1 6 0x64e35140f (.erase10 2 2 17 26 0 7 0x1a65838d450 (.failExc10 3 1 7 0x1370b3891c6 (.failContra10 3 2 8 0x5d269044c204)))))))))))))))))))),
    (.triStar 2 0 (.triStar 5 0 (.triStar 2 1 (.triStar 4 2 (.failExc10 3 1 8 0x59448e2c91c6 (.failContra10 3 2 7 0x174db40c204))))))
  ], by decide +kernel⟩

private theorem certsShard1_c3_g3_ok :
    ∃ ts, checkModelList modelsShard1_c3_g3 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 5 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 3 1 8 0x4954ce24b1c6 (.failContra10 3 2 8 0x3086946105c4)))))),
    (.triStar 2 0 (.triStar 5 2 (.triStar 5 0 (.triStar 2 1 (.triStar 4 2 (.failExc10 3 1 8 0x5544ce2c91c6 (.failContra10 3 2 6 0x59240c204))))))),
    (.triStar 6 0 (.triStar 3 2 (.failExc10 5 1 7 0x194d834e242 (.failContra10 5 2 9 0x1a7175913cb284)))),
    (.triStar 3 0 (.triStar 6 0 (.triStar 4 2 (.failExc10 5 1 7 0x142594ce342 (.failContra10 5 2 7 0x1b5d13cb284)))))
  ], by decide +kernel⟩

private theorem certsShard1_c3_g4_ok :
    ∃ ts, checkModelList modelsShard1_c3_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 6 0 (.triStar 3 2 (.failExc10 5 1 6 0x25271b382 (.failContra10 5 2 7 0x1a5513cb284))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 8 0x49550d1cf285 (.failContra10 2 2 8 0x6d9691408304))))),
    (.triStar 4 1 (.triStar 3 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 7 0x144c73cd285 (.failContra10 2 2 8 0x65b711308404)))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 7 0x1354d2873c5 (.failContra10 2 2 7 0x1a6d9210304)))))
  ], by decide +kernel⟩

private theorem certsShard1_c3_g5_ok :
    ∃ ts, checkModelList modelsShard1_c3_g5 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 7 0x1348f294345 (.failContra10 2 2 7 0x1a6d9210304))))),
    (.triStar 6 2 (.triStar 3 0 (.triStar 4 1 (.triStar 4 0 (.triStar 6 1 (.triStar 5 2 (.failExc10 2 1 6 0x5d530a185 (.erase10 2 2 13 25 0 4 0x6503cd (.erase10 2 2 13 25 1 6 0x6513903cd (.erase10 2 2 14 25 1 4 0x64f38d (.failExc10 3 0 7 0x155ca40e642 (.failContra10 3 1 6 0x713448144)))))))))))),
    (.triStar 6 2 (.triStar 4 1 (.triStar 5 2 (.failExc10 3 0 7 0x1955b40e282 (.failContra10 3 1 6 0x713448144))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x5d630a185 (.failContra10 2 2 8 0x69971134f390)))))))
  ], by decide +kernel⟩

private theorem certsShard1_c3_g6_ok :
    ∃ ts, checkModelList modelsShard1_c3_g6 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 6 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 7 0x125131cf345 (.failContra10 2 1 7 0x18599389206)))))),
    (.triStar 3 2 (.triStar 4 1 (.triStar 4 2 (.failExc10 2 0 7 0xa355513485 (.failContra10 2 1 7 0x1758e2c8246))))),
    (.triStar 4 1 (.triStar 5 2 (.triStar 6 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 7 0x154cd1cf285 (.failContra10 2 1 8 0x5995ce2c9206)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard1_c3` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard1_c3_ok :
    ∃ ts, checkModelList modelsShard1_c3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard1_c3_g0_ok) certsShard1_c3_g1_ok) certsShard1_c3_g2_ok) certsShard1_c3_g3_ok) certsShard1_c3_g4_ok) certsShard1_c3_g5_ok) certsShard1_c3_g6_ok

private theorem certsShard1_c4_g0_ok :
    ∃ ts, checkModelList modelsShard1_c4_g0 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 2 (.triStar 6 2 (.triStar 3 1 (.failExc10 2 0 7 0x135542d1385 (.failContra10 2 1 7 0x1864d288303)))))),
    (.triStar 5 2 (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x5124cb1d1385 (.failContra10 2 1 7 0x185cd288303)))))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 8 0x55348b1d1385 (.failContra10 2 1 6 0x5d634c203)))))),
    (.triStar 3 2 (.triStar 5 2 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 0 8 0x1d12d5513485 (.failContra10 2 1 6 0x29758c643))))))
  ], by decide +kernel⟩

private theorem certsShard1_c4_g1_ok :
    ∃ ts, checkModelList modelsShard1_c4_g1 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 5 0 (.failExc10 2 0 9 0x125544c744e2c5 (.failContra10 2 1 7 0x1961634c203)))),
    (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 5 1 (.triStar 4 0 (.triStar 3 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 4 2 8 0x6935112881ce (.erase10 4 0 11 28 2 7 0x1c65034b182 (.erase10 4 0 11 28 3 4 0x7192c2 (.triStar 11 1 (.failExc10 2 2 7 0x1961c3903cd (.erase10 2 1 11 23 3 5 0x1754b285 (.triStar 11 0 (.failContra10 4 1 6 0x5cf309143))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard1_c4` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard1_c4_ok :
    ∃ ts, checkModelList modelsShard1_c4 ts = true :=
  checkModelList_exists_append (certsShard1_c4_g0_ok) certsShard1_c4_g1_ok

end ClassicalSchur.TriangleRamseyFour62
