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
# Mode-1 refutation certificates, shard 3, part 19 (chunks 42 to 43, 64 models, 272 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c42_g0_ok :
    ∃ ts, checkModelList modelsShard3_c42_g0 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 7 0x1549334c289 (.failContra10 2 1 6 0x58e206143)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 2 6 0x65740f248)))),
    (.triStar 6 0 (.failExc10 2 1 6 0x59538d203 (.failContra10 2 2 6 0x61744b1c4))),
    (.triStar 7 1 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d244a204 (.failContra10 2 1 7 0x165173cc2c7)))))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g1_ok :
    ∃ ts, checkModelList modelsShard3_c42_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 7 0x1551638d306))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 9 2 (.triStar 3 1 (.triStar 4 1 (.triStar 7 1 (.triStar 8 2 (.failExc10 2 0 9 0x1349651038b28c (.failContra10 2 1 6 0x6173cd1c6)))))))))),
    (.triStar 9 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x55434c207))),
    (.triStar 8 0 (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 7 0x1551240d288 (.failContra10 2 1 6 0x5d63cb1c3)))))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g2_ok :
    ∃ ts, checkModelList modelsShard3_c42_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 9 0x1551348d30b283 (.failContra10 2 1 6 0x5d63ce185))),
    (.triStar 9 2 (.triStar 5 0 (.triStar 7 0 (.triStar 8 1 (.triStar 9 1 (.triStar 3 0 (.failExc10 2 1 6 0x4d230b288 (.failContra10 2 2 9 0x1751655140f38d)))))))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 9 1 (.triStar 8 1 (.triStar 7 0 (.failExc10 2 1 6 0x4d230b248 (.failContra10 2 2 9 0x1759551140f38d))))))),
    (.triStar 6 0 (.triStar 5 0 (.triStar 7 0 (.triStar 8 1 (.triStar 7 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x4d230b289 (.failContra10 2 2 9 0x1759551140f38d)))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g3_ok :
    ∃ ts, checkModelList modelsShard3_c42_g3 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 3 0 (.triStar 5 0 (.triStar 6 0 (.triStar 10 1 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 1 6 0x4d230b288 (.failContra10 2 2 9 0x1755459140e34f))))))))),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g4_ok :
    ∃ ts, checkModelList modelsShard3_c42_g4 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd247 (.failContra10 2 1 6 0x54e288183))),
    (.triStar 8 2 (.triStar 3 0 (.triStar 5 0 (.triStar 7 0 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 1 6 0x4d230b289 (.failContra10 2 2 9 0x165545d140f38d))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g5_ok :
    ∃ ts, checkModelList modelsShard3_c42_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 0 (.triStar 7 0 (.triStar 8 1 (.triStar 3 1 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x4d230b248 (.failContra10 2 2 9 0x1455759140e34f))))))))),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g6_ok :
    ∃ ts, checkModelList modelsShard3_c42_g6 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd247 (.failContra10 2 1 6 0x59538c206)))),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207))
  ], by decide +kernel⟩

private theorem certsShard3_c42_g7_ok :
    ∃ ts, checkModelList modelsShard3_c42_g7 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x4cc289207)),
    (.triStar 9 1 (.triStar 4 2 (.failExc10 2 0 8 0x49350f2cd308 (.failContra10 2 1 6 0x58e247183)))),
    (.triStar 4 2 (.triStar 6 1 (.triStar 8 1 (.triStar 10 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 2 9 0x1759455140f34e)))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c42` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c42_ok :
    ∃ ts, checkModelList modelsShard3_c42 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c42_g0_ok) certsShard3_c42_g1_ok) certsShard3_c42_g2_ok) certsShard3_c42_g3_ok) certsShard3_c42_g4_ok) certsShard3_c42_g5_ok) certsShard3_c42_g6_ok) certsShard3_c42_g7_ok

private theorem certsShard3_c43_g0_ok :
    ∃ ts, checkModelList modelsShard3_c43_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.triStar 8 1 (.triStar 9 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 2 9 0x1755459140e34f)))))))),
    (.triStar 10 1 (.triStar 6 1 (.triStar 8 1 (.triStar 4 0 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 2 9 0x1755459140f34e)))))))),
    (.triStar 4 2 (.triStar 6 1 (.triStar 9 1 (.triStar 10 1 (.triStar 3 0 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 2 9 0x155d650f45034e))))))))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59538c243))))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g1_ok :
    ∃ ts, checkModelList modelsShard3_c43_g1 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 3 0 (.triStar 4 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 2 9 0x1655751140f38d))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x54e247143))),
    (.triStar 4 2 (.triStar 7 1 (.triStar 8 1 (.triStar 10 1 (.triStar 3 0 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 2 9 0x165545d140f34e))))))))),
    (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59538c247))))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g2_ok :
    ∃ ts, checkModelList modelsShard3_c43_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x51234b248 (.failContra10 2 2 7 0x1655740f38a)))),
    (.triStar 3 1 (.failExc10 4 0 6 0x55338c202 (.failContra10 4 1 6 0x50d289143))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d230b248 (.failContra10 2 2 7 0x1759540f38a))))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g3_ok :
    ∃ ts, checkModelList modelsShard3_c43_g3 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g4_ok :
    ∃ ts, checkModelList modelsShard3_c43_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 1 6 0x55438c206)))),
    (.triStar 5 0 (.triStar 3 1 (.triStar 10 2 (.failExc10 2 1 6 0x4d230b248 (.failContra10 2 2 7 0x1655740f38a))))),
    (.triStar 5 0 (.triStar 5 1 (.failExc10 4 0 6 0x61244b242 (.failContra10 4 1 6 0x51334c283)))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g5_ok :
    ∃ ts, checkModelList modelsShard3_c43_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g6_ok :
    ∃ ts, checkModelList modelsShard3_c43_g6 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 1 6 0x54e248183))),
    (.triStar 6 0 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x51334c248 (.failContra10 2 2 7 0x1759540f38a))))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248)))
  ], by decide +kernel⟩

private theorem certsShard3_c43_g7_ok :
    ∃ ts, checkModelList modelsShard3_c43_g7 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 8 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 1 6 0x55438c183)))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c43` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c43_ok :
    ∃ ts, checkModelList modelsShard3_c43 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c43_g0_ok) certsShard3_c43_g1_ok) certsShard3_c43_g2_ok) certsShard3_c43_g3_ok) certsShard3_c43_g4_ok) certsShard3_c43_g5_ok) certsShard3_c43_g6_ok) certsShard3_c43_g7_ok

end ClassicalSchur.TriangleRamseyFour62
