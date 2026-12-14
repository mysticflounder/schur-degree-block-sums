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
# Mode-1 refutation certificates, shard 5, part 0 (chunk 0, 13 models, 82 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c0_g0_ok :
    ∃ ts, checkModelList modelsShard5_c0_g0 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 7 0x1c49744c1c6 (.failContra10 2 2 6 0x6d640b103))))),
    (.failExc10 3 0 9 0x1b6166903cd2c2 (.failContra10 3 1 9 0x1755264c38a1c4)),
    (.triStar 5 0 (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 7 0x1749938c1c6 (.failContra10 2 1 6 0x6983cd103))))),
    (.triStar 4 2 (.triStar 6 0 (.failExc10 2 1 7 0x1849a34f1c5 (.failContra10 2 2 9 0x1b5545902ca244))))
  ], by decide +kernel⟩

private theorem certsShard5_c0_g1_ok :
    ∃ ts, checkModelList modelsShard5_c0_g1 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 7 0x195d238c1c6 (.failContra10 2 2 7 0x1b59440b244)))))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1649a44c1c6 (.failContra10 2 1 6 0x6533c8143)))),
    (.failExc10 2 1 9 0x184da48d20f1c5 (.failContra10 2 2 9 0x1b55640b294244)),
    (.triStar 6 2 (.triStar 5 0 (.failExc10 2 0 6 0x71944e143 (.failContra10 2 1 7 0x1259a1cf2c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c0_g2_ok :
    ∃ ts, checkModelList modelsShard5_c0_g2 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 3 1 (.failExc10 2 0 7 0x197123911c5 (.failContra10 2 2 9 0x156d44ca409206)))),
    (.triStar 2 1 (.triStar 6 2 (.triStar 4 2 (.triStar 6 0 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 0 6 0x71944e143 (.erase10 2 1 7 19 0 9 0xd2cf1d859349a (.erase10 2 1 7 19 2 8 0x34f1d859349a (.erase10 2 1 7 22 2 9 0x184d23483d62c7 (.erase10 2 1 7 24 0 9 0x136123483d62c7 (.erase10 2 1 7 24 2 8 0x4d848f34b207 (.erase10 2 1 7 26 0 7 0x1359a34f2c7 (.erase10 2 1 8 18 0 7 0x1a5923cb207 (.erase10 2 1 8 18 2 8 0x61648f34b207 (.erase10 2 1 8 19 2 7 0x135923cb207 (.erase10 2 1 8 22 3 5 0x164d2207 (.erase10 2 1 8 24 2 5 0xf613207 (.erase10 2 1 8 24 3 5 0x184d2207 (.erase10 2 1 8 26 2 5 0x123da207 (.erase10 2 1 8 26 3 5 0x1a4d2207 (.erase10 2 1 11 18 2 6 0x2da4d2207 (.erase10 2 1 11 24 0 4 0x6122c8 (.erase10 2 1 11 24 3 5 0x183cb207 (.erase10 2 1 11 26 3 4 0x68f2c8 (.triStar 26 0 (.erase10 2 1 13 24 2 5 0x1a60f348 (.erase10 2 1 13 26 3 6 0x68f34b207 (.erase10 2 1 15 22 3 6 0x58f34b207 (.triStar 15 0 (.erase10 2 1 15 24 3 4 0x60f34b (.failExc10 3 0 5 0x1a60f342 (.failContra10 3 2 6 0x5942c9144))))))))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 6 2 (.triStar 4 1 (.failExc10 2 0 8 0x49c5ce1d1305 (.failContra10 2 2 6 0x6d540a183))))),
    (.triStar 6 0 (.triStar 3 2 (.failExc10 4 1 7 0x1b4d540a205 (.failContra10 4 2 9 0x1465260e24d1c2))))
  ], by decide +kernel⟩

private theorem certsShard5_c0_g3_ok :
    ∃ ts, checkModelList modelsShard5_c0_g3 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 5 1 (.failExc10 2 1 9 0x1a5d44cc2111c4 (.failContra10 2 2 7 0x1855634b283))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c0` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c0_ok :
    ∃ ts, checkModelList modelsShard5_c0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c0_g0_ok) certsShard5_c0_g1_ok) certsShard5_c0_g2_ok) certsShard5_c0_g3_ok

end ClassicalSchur.TriangleRamseyFour62
