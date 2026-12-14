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
# Mode-1 refutation certificates, shard 1, part 3 (chunk 6, 3 models, 82 `HTree` nodes)

Each theorem `certsShard1_cK_ok` checks the models of `modelsShard1_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard1_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard1_c6` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard1_c6_ok :
    ∃ ts, checkModelList modelsShard1_c6 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 4 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 5 1 (.triStar 4 0 (.triStar 4 1 (.triStar 3 1 (.triStar 5 0 (.triStar 6 0 (.failExc10 5 2 8 0x5525912cf24a (.erase10 5 0 7 23 1 6 0x617407306 (.erase10 5 0 7 24 2 5 0x185cc1c3 (.erase10 5 0 7 24 3 4 0x60c1c6 (.triStar 7 1 (.erase10 5 0 12 19 3 5 0x174cc1c3 (.triStar 12 1 (.erase10 5 0 16 23 3 6 0x5d0307183 (.triStar 23 1 (.failExc10 2 2 8 0x61c6d13ce40d (.failExc10 4 0 6 0x71034b182 (.erase10 4 2 7 20 1 8 0x6d351128e207 (.erase10 2 0 8 19 3 5 0x144c81c3 (.erase10 2 0 9 20 3 6 0x509207103 (.triStar 9 1 (.failContra10 4 2 7 0x154d438a207)))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 5 1 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 2 7 0x196913d038d (.erase10 2 0 7 18 3 5 0x134881c3 (.triStar 7 1 (.triStar 18 1 (.erase10 2 0 7 20 2 6 0x5122481c4 (.erase10 2 0 8 20 3 4 0x5081c4 (.erase10 2 1 11 21 3 5 0x1754b285 (.triStar 21 0 (.failExc10 3 1 5 0x1c4cb1c4 (.failContra10 3 2 6 0x594309212))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 5 1 (.triStar 4 0 (.triStar 4 1 (.triStar 3 1 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 2 8 0x6d96913903cd (.erase10 2 0 7 18 1 6 0x4d2247204 (.erase10 2 0 8 20 3 5 0x144881c3 (.triStar 20 1 (.erase10 2 0 9 18 3 6 0x489207103 (.triStar 9 1 (.erase10 2 1 10 21 2 7 0x1754c2ca185 (.erase10 2 1 10 21 3 4 0x5d5286 (.triStar 10 0 (.erase10 2 1 12 23 3 6 0x5cc2ca185 (.triStar 23 0 (.failExc10 3 2 8 0x61940c252215 (.erase10 3 0 10 26 3 4 0x68f285 (.triStar 26 1 (.erase10 3 0 13 23 1 6 0x7173cd282 (.failExc10 4 0 5 0x1b5cd2c2 (.failContra10 4 2 5 0x14292387)))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

end ClassicalSchur.TriangleRamseyFour62
