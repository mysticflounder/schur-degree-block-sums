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
# Mode-1 refutation certificates, shard 0, part 5 (chunks 27 to 32, 64 models, 992 `HTree` nodes)

Each theorem `certsShard0_cK_ok` checks the models of `modelsShard0_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard0_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard0_c27_g0_ok :
    ∃ ts, checkModelList modelsShard0_c27_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 0 (.triStar 4 0 (.triStar 2 1 (.triStar 5 2 (.failExc10 3 0 8 0x65348740c204 (.failContra10 3 1 6 0x3966da282))))))),
    (.triStar 2 0 (.triStar 3 2 (.triStar 4 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 2 7 0x1d6da3ca1c5 (.erase10 2 0 6 19 3 10 0x5544d648c2d0386 (.erase10 2 0 6 20 2 6 0x594490386 (.erase10 2 0 6 21 3 8 0x2d0193496554 (.erase10 2 0 11 19 1 9 0x1359448c40e2c6 (.erase10 2 0 11 20 3 8 0x4d64903862d4 (.erase10 2 0 11 21 1 5 0x1454c2c6 (.erase10 2 0 11 21 3 8 0x55449030e2c6 (.triStar 11 2 (.erase10 2 0 11 22 2 8 0x4d258c19038b (.erase10 2 0 12 19 1 5 0x144cc2c6 (.erase10 2 0 12 19 3 8 0x5944ce40c2c6 (.triStar 19 2 (.erase10 2 0 12 21 1 6 0x59519030b (.failExc10 3 0 7 0x1b55640c1c4 (.failContra10 3 1 7 0x1c49d34e282)))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 2 (.triStar 4 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 2 7 0x1b68d28f1c5 (.erase10 2 0 6 18 2 7 0x103864d5494 (.erase10 2 0 6 19 3 10 0x5925544cc2d0386 (.triStar 19 2 (.erase10 2 0 6 20 3 4 0x513486 (.erase10 2 0 6 22 3 8 0x30b592553406 (.triStar 6 1 (.erase10 2 0 11 18 1 6 0x2d2553406 (.erase10 2 0 11 18 3 8 0x55448c40e2c6 (.erase10 2 0 11 19 1 6 0x3944d22c6 (.erase10 2 0 11 20 3 5 0x123942c6 (.erase10 2 0 11 22 3 4 0x59348b (.triStar 11 2 (.erase10 2 0 12 18 3 5 0x133122c6 (.triStar 18 1 (.erase10 2 0 12 19 3 4 0x4cc2c6 (.triStar 19 2 (.erase10 2 0 12 20 2 5 0x1239430b (.erase10 2 0 12 20 3 4 0x512306 (.triStar 20 1 (.erase10 2 0 14 18 3 4 0x48e2c6 (.erase10 2 0 14 22 2 5 0x1648e306 (.erase10 2 0 14 22 3 4 0x592386 (.triStar 14 1 (.failExc10 3 0 5 0x16550304 (.failContra10 3 1 5 0x1448e182)))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 3 1 (.triStar 4 1 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 2 7 0x1b68f347285 (.erase10 2 0 6 18 2 7 0x103864d5494 (.erase10 2 0 6 19 3 10 0x5925544cc2d0386 (.triStar 19 2 (.erase10 2 0 6 20 3 4 0x513486 (.erase10 2 0 11 18 2 6 0x49330e2c6 (.erase10 2 0 11 18 3 8 0x5524d030b386 (.triStar 18 1 (.erase10 2 0 11 19 3 5 0x1330e2c6 (.erase10 2 0 11 20 2 5 0x134142c6 (.erase10 2 0 11 20 3 4 0x5122c6 (.triStar 20 1 (.erase10 2 0 12 18 1 6 0x55238c2c6 (.erase10 2 0 12 18 3 5 0x1449030b (.erase10 2 0 12 20 3 4 0x51030b (.erase10 2 0 16 18 3 4 0x490306 (.triStar 18 2 (.failExc10 3 0 6 0x747510304 (.failContra10 3 1 7 0x1b55a34e282)))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c27_g1_ok :
    ∃ ts, checkModelList modelsShard0_c27_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 2 (.failExc10 3 0 9 0x1475260c4081c4 (.failContra10 3 1 7 0x1b4dc34e282)))),
    (.failExc10 2 0 9 0x125133063d5444 (.failContra10 2 1 9 0x185995ca2502c5)),
    (.triStar 3 0 (.triStar 5 1 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 8 0x5533064913c4 (.failContra10 2 1 8 0x2505d960b585)))))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 8 0x5533065113c4 (.failContra10 2 1 9 0x1759960a2502c5))))
  ], by decide +kernel⟩

private theorem certsShard0_c27_g2_ok :
    ∃ ts, checkModelList modelsShard0_c27_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x144d21913c4 (.failContra10 2 1 9 0x195d858a2502c5)))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 1 6 0x61630b144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 1 6 0x61630b144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 1 6 0x61730b144)))
  ], by decide +kernel⟩

private theorem certsShard0_c27_g3_ok :
    ∃ ts, checkModelList modelsShard0_c27_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 2 0 (.triStar 4 2 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x154d2310194384 (.erase10 2 2 13 27 1 7 0x1c6cf347143 (.failExc10 3 0 7 0x1069535d485 (.erase10 3 1 7 19 0 8 0x7136ca24f307 (.erase10 3 1 7 25 2 7 0xf3074dc65b (.erase10 3 1 7 27 0 6 0x6ca24f307 (.erase10 2 2 13 27 3 4 0x6cd1c5 (.triStar 27 0 (.erase10 2 2 15 28 3 6 0x70f347143 (.erase10 3 1 9 22 3 9 0x1359c24a31b1cf (.erase10 3 1 9 27 0 6 0x6ca3cc247 (.erase10 3 1 9 27 2 4 0x6cf309 (.erase10 3 1 10 19 2 8 0x5994cf3091ca (.erase10 3 1 10 27 0 4 0x6cf289 (.erase10 3 1 12 19 2 8 0x5994c91cc29b (.erase10 3 1 15 19 3 5 0x1329b3cc (.failExc10 4 1 8 0x5174c93863c8 (.failContra10 4 2 7 0x1541229b343)))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 7 0x104d2395504 (.erase10 2 1 8 22 2 8 0x69858a2112d7 (.erase10 2 1 8 23 0 6 0x5ca2512c8 (.erase10 2 1 8 26 0 4 0x6985c8 (.erase10 2 1 9 23 0 6 0x5ca44b248 (.erase10 2 1 9 23 2 4 0x5d12c9 (.erase10 2 1 10 22 0 9 0xa44b65a598217 (.erase10 2 1 10 23 0 4 0x5d1289 (.erase10 2 1 10 25 0 4 0x65758a (.erase10 2 1 11 25 0 6 0x6994482d7 (.erase10 2 1 11 26 2 7 0x1a61644b288 (.failExc10 3 0 8 0x49b69018d2c5 (.erase10 3 1 10 28 2 9 0x73cc7594d629c (.erase10 3 1 10 29 2 7 0x164dd1cf30a (.erase10 3 1 15 19 3 5 0x1c2933dd (.triStar 19 2 (.erase10 3 2 8 20 3 6 0x617508102 (.erase10 3 2 14 23 1 4 0x5d4388 (.erase10 3 2 14 23 3 4 0x5ce204 (.triStar 23 0 (.erase10 3 2 17 24 3 6 0x611388102 (.erase10 2 1 9 25 3 8 0x59960b289211 (.failExc10 4 1 9 0x93d9755214398 (.failContra10 4 2 9 0x126d64d034c283))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x1251355018e304 (.erase10 2 1 8 25 0 7 0x112c8697599 (.erase10 2 1 8 25 2 7 0x1a5992912c8 (.erase10 2 1 8 26 0 8 0x59a64a2512c8 (.erase10 2 1 9 22 0 7 0x1a65644b248 (.erase10 2 1 9 23 2 8 0x5da58b291248 (.erase10 2 1 9 25 0 7 0x1758a2c9219 (.erase10 2 1 9 26 0 6 0x6912ca248 (.erase10 2 1 9 26 3 7 0x1668b291248 (.erase10 2 1 10 26 0 6 0x6562c968a (.erase10 2 1 11 26 3 5 0x1a44b289 (.triStar 11 0 (.failExc10 3 0 9 0x1251971018d2c5 (.failContra10 3 2 5 0x1a4ce202)))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c27` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c27_ok :
    ∃ ts, checkModelList modelsShard0_c27 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c27_g0_ok) certsShard0_c27_g1_ok) certsShard0_c27_g2_ok) certsShard0_c27_g3_ok

private theorem certsShard0_c28_g0_ok :
    ∃ ts, checkModelList modelsShard0_c28_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 7 0xc3925544c4 (.erase10 2 1 8 24 3 9 0x1665868a25120b (.erase10 2 1 8 25 3 10 0x5d66092912192da (.erase10 2 1 9 23 3 9 0x185d924a44868b (.erase10 2 1 10 22 3 8 0x61958a4482da (.erase10 2 1 10 23 3 8 0x5976512482ca (.erase10 2 1 10 24 2 8 0x5d66112c920a (.erase10 2 2 15 29 0 6 0x75c3cd1c3 (.failExc10 3 0 7 0xb354719485 (.failContra10 3 1 7 0xa3d85d575b)))))))))))))))))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 3 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x144954d018e304 (.erase10 2 1 8 23 3 8 0x44b21961759a (.erase10 2 1 9 23 2 9 0x195da60a21124b (.erase10 2 1 9 24 2 9 0x1959a60a44920b (.erase10 2 1 9 25 3 9 0x1669864a44920b (.erase10 2 1 10 23 3 9 0x1665761124a20b (.erase10 2 2 15 27 0 6 0x6dc3cd1c3 (.failExc10 3 0 9 0x1449c65018d2c5 (.failContra10 3 1 8 0x61724a6cf315))))))))))))))))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x154d449018e304 (.erase10 2 1 8 23 0 8 0x28b21a6195d6 (.erase10 2 1 8 26 0 9 0x1969858a2512c8 (.erase10 2 1 9 23 0 9 0x1a5d858a21124b (.failExc10 3 0 9 0x154d675018d2c5 (.erase10 3 1 7 23 0 8 0x28c1dc69b5d4 (.erase10 3 1 9 27 0 8 0x6946cf28c247 (.erase10 3 1 9 28 3 8 0x3cc25b69751c (.erase10 3 1 15 23 3 8 0x5d470a24730f (.failExc10 4 1 9 0x155dc4892063ce (.failContra10 4 2 9 0x1a4dd51028d303)))))))))))))))))),
    (.triStar 3 0 (.triStar 2 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.triStar 2 1 (.triStar 3 2 (.failExc10 2 2 7 0x1b68e3481c3 (.erase10 2 0 6 22 2 6 0x195513592 (.erase10 2 0 11 19 3 9 0x125544cc44f2c6 (.erase10 2 0 11 20 3 8 0x44b1964d5494 (.erase10 2 0 11 22 1 8 0x4d65541913cb (.erase10 2 0 12 22 3 9 0x134945913cc2c6 (.erase10 2 1 9 24 2 7 0x19610289144 (.erase10 2 1 10 23 2 7 0x195d0289144 (.failExc10 3 0 9 0x1d69958c20b1d0 (.failContra10 3 1 7 0x1c61738d289))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c28_g1_ok :
    ∃ ts, checkModelList modelsShard0_c28_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 2 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.triStar 2 1 (.triStar 3 2 (.failExc10 2 2 7 0x1b68e347203 (.erase10 2 0 6 22 2 6 0x195513592 (.erase10 2 0 11 21 1 10 0x59349431118f2d5 (.erase10 2 0 11 22 3 8 0x59454c1913cb (.erase10 2 0 12 19 3 9 0x125154cb44f306 (.erase10 2 0 12 20 3 7 0x1550b19130f (.erase10 2 0 12 22 1 8 0x4d65541913cc (.erase10 2 1 9 23 2 7 0x195d0289144 (.erase10 2 1 10 24 2 7 0x19610289144 (.failExc10 3 0 9 0x1d69958b1cc210 (.failContra10 3 1 7 0x1c61738d24a))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 2 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.triStar 4 0 (.triStar 2 1 (.triStar 3 2 (.failExc10 2 2 8 0x71b68e347203 (.erase10 2 0 11 21 3 9 0x155944cc44f2c6 (.erase10 2 0 12 18 3 9 0x125944cb44f306 (.erase10 2 1 9 25 3 4 0x650245 (.failExc10 3 2 6 0x51344f144 (.erase10 3 0 7 18 2 8 0x55b49030b207 (.erase10 3 0 7 18 3 9 0x1571b49030b207 (.triStar 7 1 (.triStar 18 1 (.erase10 2 0 11 19 2 7 0x125131913cb (.erase10 2 0 15 18 2 7 0x135063122cf (.erase10 2 0 15 19 1 7 0x154933113cb (.erase10 3 0 7 21 1 5 0x154122c7 (.erase10 3 0 7 21 3 6 0x55240c2c7 (.triStar 7 2 (.erase10 2 0 11 20 2 8 0x3154914d43cb (.erase10 2 0 11 21 1 6 0x55330644b (.erase10 2 0 11 22 3 8 0x5164cc44b18f (.erase10 2 0 12 19 2 7 0x144cb19130f (.erase10 3 0 7 25 3 6 0x6553102c7 (.triStar 7 2 (.triStar 25 0 (.erase10 3 0 12 18 2 5 0x153122c7 (.triStar 18 1 (.erase10 2 0 6 18 2 6 0x51148c2c6 (.erase10 2 0 6 20 2 6 0x50b4cc486 (.erase10 2 0 11 20 3 6 0x5123cc2c6 (.erase10 2 0 11 22 2 6 0x5913cc2c6 (.erase10 2 0 12 20 1 6 0x5113cc2c6 (.erase10 2 0 12 20 3 6 0x5113cc2c6 (.triStar 20 2 (.erase10 2 0 15 22 3 5 0x1644f30b (.triStar 15 2 (.erase10 2 0 17 22 3 4 0x59130b (.triStar 17 2 (.failContra10 3 1 8 0x75760e286589)))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 2 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.triStar 5 0 (.triStar 2 1 (.triStar 3 2 (.failExc10 2 2 8 0x71b68e3481c3 (.erase10 2 0 6 22 2 6 0x5944d13c6 (.erase10 2 0 11 18 3 9 0x125944cc44f2c6 (.erase10 2 0 12 21 3 9 0x155944cb44f306 (.erase10 2 1 10 25 3 4 0x650284 (.failExc10 3 2 6 0x51344f144 (.erase10 3 0 7 18 1 8 0x2d031571b487 (.erase10 3 0 7 18 3 7 0x156d240c2c7 (.triStar 7 2 (.triStar 18 2 (.erase10 3 0 7 21 1 8 0x65b54c2c8407 (.erase10 3 0 7 25 1 5 0x106d2647 (.erase10 3 0 7 25 3 4 0x6d9487 (.erase10 3 0 8 18 2 6 0x6522d0207 (.erase10 3 0 8 18 3 7 0x1954c2d2207 (.triStar 8 1 (.triStar 18 1 (.erase10 2 0 12 19 2 7 0x125131913cc (.erase10 3 0 8 21 1 5 0x15312207 (.erase10 3 0 8 21 3 6 0x55030b207 (.triStar 8 2 (.erase10 2 0 11 19 2 8 0x55448c3cb453 (.erase10 2 0 12 20 2 7 0x125132c63cc (.erase10 2 0 12 21 1 5 0x154cb3cc (.erase10 2 0 12 22 3 7 0x124d62d118c (.erase10 3 0 8 25 3 5 0xb655207 (.triStar 8 2 (.triStar 25 0 (.erase10 3 0 11 18 2 5 0x152d2307 (.triStar 18 1 (.erase10 2 0 6 18 2 6 0x50f48c2c6 (.erase10 2 0 6 20 2 6 0x50c4cb486 (.erase10 2 0 11 20 1 6 0x50f3112c6 (.erase10 2 0 11 20 3 5 0x124542c6 (.triStar 20 2 (.erase10 2 0 12 22 2 6 0x5913cc2c6 (.erase10 2 0 15 22 3 4 0x58f30b (.triStar 15 2 (.erase10 2 0 17 22 3 4 0x5913cb (.triStar 17 2 (.failContra10 3 1 8 0x75760d24658a)))))))))))))))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c28` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c28_ok :
    ∃ ts, checkModelList modelsShard0_c28 ts = true :=
  checkModelList_exists_append (certsShard0_c28_g0_ok) certsShard0_c28_g1_ok

private theorem certsShard0_c29_g0_ok :
    ∃ ts, checkModelList modelsShard0_c29_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 2 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 2 8 0x69d70e3481c3 (.erase10 2 0 6 20 3 10 0x59551348c2d13c6 (.erase10 2 0 6 21 2 6 0x5534913c6 (.erase10 2 0 6 22 3 8 0x2d11944d6552 (.erase10 2 0 11 18 2 8 0x5154cf1912d2 (.erase10 2 0 11 19 2 7 0x112c65154d2 (.erase10 2 0 11 21 3 8 0x4d254c44f2c6 (.erase10 2 0 11 22 1 5 0x1558c2c6 (.erase10 2 0 11 22 3 8 0x5954d130f2c6 (.erase10 2 0 12 18 2 8 0x51348644f30b (.erase10 2 0 12 20 1 5 0x1219430b (.erase10 2 0 12 20 3 7 0x1549444c2c6 (.erase10 2 1 9 25 2 7 0x17650289144 (.erase10 2 1 10 24 2 7 0x17610289144 (.failExc10 3 0 5 0x1059430b (.failContra10 3 1 7 0x1a65838d24a))))))))))))))))))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d240d143 (.failContra10 2 2 9 0x1d71b691389204))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d240d143 (.failContra10 2 2 9 0x1d71b691389204))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d240d143 (.failContra10 2 2 9 0x1d71b691389204)))
  ], by decide +kernel⟩

private theorem certsShard0_c29_g1_ok :
    ∃ ts, checkModelList modelsShard0_c29_g1 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x1551349038b185 (.failContra10 2 1 9 0x19617591289204)),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d244f144 (.failContra10 2 2 9 0x1d71b68e3481c3))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d244f144 (.failContra10 2 2 9 0x1d71b68e3481c3))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d244f144 (.failContra10 2 2 9 0x1d71b68e3481c3)))
  ], by decide +kernel⟩

private theorem certsShard0_c29_g2_ok :
    ∃ ts, checkModelList modelsShard0_c29_g2 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x1449334b1953c4 (.failContra10 2 1 9 0x1865758738c283)),
    (.triStar 5 1 (.triStar 3 1 (.failExc10 2 0 8 0x3464d548f504 (.failContra10 2 1 9 0x1865758738c283)))),
    (.triStar 5 0 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 9 0x154d434b1923c4 (.failContra10 2 1 8 0x1ce3195d8583))))),
    (.failExc10 2 0 9 0x1355434b1923c4 (.failContra10 2 1 9 0x1765858a1ce303))
  ], by decide +kernel⟩

private theorem certsShard0_c29_g3_ok :
    ∃ ts, checkModelList modelsShard0_c29_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x154d234b1943c4 (.failContra10 2 1 9 0x166585c738c283))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c29` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c29_ok :
    ∃ ts, checkModelList modelsShard0_c29 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c29_g0_ok) certsShard0_c29_g1_ok) certsShard0_c29_g2_ok) certsShard0_c29_g3_ok

private def certsShard0_c30_D1 : Dom4 :=
  ⟨30, ⟨⟨⟨⟨0x3ffc0000, 0x3ffc0, 0x3c8a60, 0x2c256840⟩, ⟨0x1a16a440, 0x1d026104, 0x1c0019e, 0x3f7e5242⟩, ⟨0x22fd1462, 0x3fc12486, 0x25e84b12, 0x13c2140e⟩, ⟨0x3fbca982, 0xc8123a, 0x2d884aa, 0x25c15016⟩⟩⟩, ⟨⟨⟨0x13da830a, 0x20e908b2, 0x140119d, 0x2a437585⟩, ⟨0x24815195, 0x1282158d, 0x148fefc1, 0x973ff41⟩, ⟨0x22859ee1, 0x5295b91, 0x25096a9, 0x8812b9⟩, ⟨0x20611ab1, 0x111a9789, 0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0x3ffc0000, 0x3ffc0, 0x7c05580, 0x124a0690⟩, ⟨0x21a11908, 0x20d99280, 0x17dc3e02, 0x824282e⟩, ⟨0x181ca216, 0xd24416a, 0x2831804e, 0x1e5cc0d2⟩, ⟨0x18060076, 0x3ffb01c2, 0x383f0a06, 0x1f260d22⟩⟩⟩, ⟨⟨⟨0x1e046432, 0x2db0f00a, 0xaa9dbc1, 0x5046969⟩, ⟨0x13226d61, 0x456e691, 0x820286d, 0x10062075⟩, ⟨0x81aa255, 0x2015a84d, 0x302baa45, 0x3147ff81⟩, ⟨0xc91f949, 0xe026431, 0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0x3ffc0002, 0x3ffc1, 0x38032018, 0x1909124⟩, ⟨0x44842a4, 0x2240c58, 0x3ddbc022, 0x3bb58512⟩, ⟨0x3e6e488a, 0x3bb69812, 0x3dda30a2, 0x39d92322⟩, ⟨0x3e6d460a, 0x7fccc06, 0x3bb43152, 0x3c6c22ca⟩⟩⟩, ⟨⟨⟨0x7fc18c6, 0x7fc0746, 0x3413f3a1, 0x10b3bd51⟩, ⟨0x84f6ec9, 0x290bf3a1, 0x2313bd51, 0x260b6ec9⟩, ⟨0x14636ec9, 0x18c373a1, 0x987b551, 0x630dfc5⟩, ⟨0x30cdfc5, 0xe4dfc5, 0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0x3fffc, 0x3ffc003c, 0x3, 0x3⟩, ⟨0x3, 0x3, 0x3ff80001, 0x3ffc0001⟩, ⟨0x3ffc0001, 0x3ffc0001, 0x3fdc0001, 0x3ffc0001⟩, ⟨0x3ffc0001, 0x3bfc0001, 0x3ffc0001, 0x37fc0001⟩⟩⟩, ⟨⟨⟨0x3ffc0001, 0x3ffc0001, 0x3ff82, 0x3ffc2⟩, ⟨0x3ffc2, 0x3fbc2, 0x3ffc2, 0x3ffc2⟩, ⟨0x3ffc2, 0x3ffc2, 0x3dfc2, 0x37fc2⟩, ⟨0x3ffc2, 0x3ffc2, 0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0x5, 0x5, 0, 0x1⟩, ⟨0x1, 0, 0x5, 0x5⟩, ⟨0x5, 0x5, 0x5, 0x5⟩, ⟨0x5, 0x5, 0x5, 0x5⟩⟩⟩, ⟨⟨⟨0x5, 0x5, 0x5, 0x5⟩, ⟨0x5, 0x5, 0x5, 0x5⟩, ⟨0x5, 0x5, 0x5, 0x5⟩, ⟨0x5, 0x5, 0x5, 0x5⟩⟩⟩⟩⟩

private def certsShard0_c30_T1 : HTree :=
  (.triStar 6 1 (.triStar 18 1 (.erase10 3 0 6 26 3 8 0x6d269034e2c6 (.erase10 3 0 11 27 1 8 0x6da55034e18b (.erase10 3 0 13 27 3 9 0x1d6da49038d2c6 (.triStar 13 1 (.erase10 3 0 14 18 3 7 0x1b49038d2c6 (.erase10 3 0 14 27 3 7 0x126d038d2c6 (.erase10 3 0 16 18 1 7 0x1a54e4122c6 (.erase10 3 0 16 26 2 5 0x12690386 (.erase10 4 0 6 20 3 8 0x51b4913cd286 (.erase10 4 0 10 20 2 6 0x3d465218a (.erase10 4 0 10 27 1 5 0x1b48d18a (.erase10 4 0 13 20 3 7 0x144913cd286 (.erase10 4 0 13 25 1 6 0x4943cd646 (.erase10 4 0 15 18 3 7 0x1949134f286 (.erase10 5 2 11 25 3 4 0x64b183 (.splitEdge 6 19 .skip .skip (.triStar 19 2 (.triStar 6 1 (.triStar 20 2 (.erase10 3 0 6 26 2 6 0x69238d2c6 (.triStar 6 1 (.triStar 13 2 (.erase10 2 1 8 22 0 8 0x28e21765859a (.erase10 2 1 10 23 3 8 0x30829a599617 (.erase10 3 0 6 27 3 7 0x1b48e40b346 (.triStar 6 2 (.triStar 27 1 (.erase10 4 0 13 25 3 6 0x65148f346 (.triStar 13 2 (.erase10 2 1 7 24 0 8 0x65a60c2881ce (.erase10 2 1 7 26 0 7 0x1761a28e207 (.erase10 2 1 12 25 3 8 0x5d864e1ca20c (.erase10 4 0 15 25 3 6 0x6513cd286 (.triStar 15 1 (.triStar 11 0 (.triStar 25 2 (.erase10 2 1 8 26 3 8 0x5d668a3081ce (.erase10 2 1 10 26 3 6 0x68c38a207 (.triStar 10 0 (.failContra10 4 2 4 0x6891c5)))))))))))))))))))))))) (.splitExc 18 (.erase10 18 1 6 23 0 4 0x6574c6 (.erase10 18 1 6 23 2 6 0x6c6657553 (.erase10 18 1 6 27 2 4 0x6d74c6 (.erase10 3 0 6 26 1 5 0x1a2db406 (.erase10 3 0 11 26 3 5 0x1239a2c6 (.erase10 3 0 13 18 3 5 0x1a48e34b (.triStar 13 2 (.triStar 18 1 (.triStar 27 2 (.triStar 18 2 (.erase10 2 1 7 24 0 8 0x65a60c2881ce (.erase10 2 1 7 26 0 9 0x1759968c20e287 (.erase10 2 1 12 25 3 8 0x5d864e1ca20c (.erase10 4 0 10 20 3 4 0x50f34a (.triStar 20 1 (.triStar 21 0 (.erase10 2 1 7 23 2 7 0x185cc29a387 (.erase10 2 1 7 25 0 7 0x185d930a207 (.erase10 2 1 8 22 2 8 0x65859730a1c8 (.erase10 2 1 8 25 0 8 0x59764e30a207 (.erase10 2 1 14 25 3 6 0x64c20738a (.triStar 25 0 (.erase10 4 0 10 27 3 4 0x6d13ca (.triStar 27 2 (.erase10 2 1 8 22 0 7 0xa1da658588 (.erase10 2 1 14 22 0 5 0x16307388 (.failContra10 4 2 4 0x593385))))))))))))))))))))))))))) (.erase10 18 0 18 0 0 6 0x185840c2 (.erase10 18 2 18 0 2 6 0x1d71a505 (.triStar 18 1 (.splitExc 6 (.erase10 6 3 0 25 0 4 0x154d9 (.triStar 25 2 (.triStar 23 0 (.deadRow 0)))) (.erase10 6 3 0 25 0 4 0x154d9 (.triStar 25 2 (.triStar 23 0 (.deadRow 0)))) (.erase10 6 3 0 25 0 4 0x154d9 (.triStar 25 2 (.triStar 23 0 (.deadRow 0)))) (.erase10 6 0 6 1 0 6 0x481c40c2 (.erase10 6 1 6 1 1 6 0x4d30b289 (.failContra10 6 2 6 0x5140f385))) (.erase10 6 0 6 1 0 6 0x481c40c2 (.erase10 6 1 6 1 1 6 0x4d30b289 (.failContra10 6 2 6 0x5140f385))))))) (.erase10 18 1 6 23 0 4 0x6574c6 (.erase10 18 1 6 23 2 6 0x6c6657553 (.erase10 18 1 6 27 2 4 0x6d74c6 (.erase10 3 0 6 26 1 5 0x1a2db406 (.erase10 3 0 11 26 3 5 0x1239a2c6 (.erase10 3 0 13 18 3 5 0x1a48e34b (.triStar 13 2 (.triStar 18 1 (.triStar 27 2 (.triStar 18 2 (.erase10 2 1 7 24 0 8 0x65a60c2881ce (.erase10 2 1 7 26 0 9 0x1759968c20e287 (.erase10 2 1 12 25 3 8 0x5d864e1ca20c (.erase10 4 0 10 20 3 4 0x50f34a (.triStar 20 1 (.triStar 21 0 (.erase10 2 1 7 23 2 7 0x185cc29a387 (.erase10 2 1 7 25 0 7 0x185d930a207 (.erase10 2 1 8 22 2 8 0x65859730a1c8 (.erase10 2 1 8 25 0 8 0x59764e30a207 (.erase10 2 1 14 25 3 6 0x64c20738a (.triStar 25 0 (.erase10 4 0 10 27 3 4 0x6d13ca (.triStar 27 2 (.erase10 2 1 8 22 0 7 0xa1da658588 (.erase10 2 1 14 22 0 5 0x16307388 (.failContra10 4 2 4 0x593385))))))))))))))))))))))))))) (.erase10 18 1 6 23 0 4 0x6574c6 (.erase10 18 1 6 23 2 6 0x6c6657553 (.erase10 18 1 6 27 2 4 0x6d74c6 (.erase10 3 0 6 26 1 5 0x1a2db406 (.erase10 3 0 11 26 3 5 0x1239a2c6 (.erase10 3 0 13 18 3 5 0x1a48e34b (.triStar 13 2 (.triStar 18 1 (.triStar 27 2 (.triStar 18 2 (.erase10 2 1 7 24 0 8 0x65a60c2881ce (.erase10 2 1 7 26 0 9 0x1759968c20e287 (.erase10 2 1 12 25 3 8 0x5d864e1ca20c (.erase10 4 0 10 20 3 4 0x50f34a (.triStar 20 1 (.triStar 21 0 (.erase10 2 1 7 23 2 7 0x185cc29a387 (.erase10 2 1 7 25 0 7 0x185d930a207 (.erase10 2 1 8 22 2 8 0x65859730a1c8 (.erase10 2 1 8 25 0 8 0x59764e30a207 (.erase10 2 1 14 25 3 6 0x64c20738a (.triStar 25 0 (.erase10 4 0 10 27 3 4 0x6d13ca (.triStar 27 2 (.erase10 2 1 8 22 0 7 0xa1da658588 (.erase10 2 1 14 22 0 5 0x16307388 (.failContra10 4 2 4 0x593385))))))))))))))))))))))))))) (.erase10 18 1 6 23 0 4 0x6574c6 (.erase10 18 1 6 23 2 6 0x6c6657553 (.erase10 18 1 6 27 2 4 0x6d74c6 (.erase10 3 0 6 26 1 5 0x1a2db406 (.erase10 3 0 11 26 3 5 0x1239a2c6 (.erase10 3 0 13 18 3 5 0x1a48e34b (.triStar 13 2 (.triStar 18 1 (.triStar 27 2 (.triStar 18 2 (.erase10 2 1 7 24 0 8 0x65a60c2881ce (.erase10 2 1 7 26 0 9 0x1759968c20e287 (.erase10 2 1 12 25 3 8 0x5d864e1ca20c (.erase10 4 0 10 20 3 4 0x50f34a (.triStar 20 1 (.triStar 21 0 (.erase10 2 1 7 23 2 7 0x185cc29a387 (.erase10 2 1 7 25 0 7 0x185d930a207 (.erase10 2 1 8 22 2 8 0x65859730a1c8 (.erase10 2 1 8 25 0 8 0x59764e30a207 (.erase10 2 1 14 25 3 6 0x64c20738a (.triStar 25 0 (.erase10 4 0 10 27 3 4 0x6d13ca (.triStar 27 2 (.erase10 2 1 8 22 0 7 0xa1da658588 (.erase10 2 1 14 22 0 5 0x16307388 (.failContra10 4 2 4 0x593385))))))))))))))))))))))))))))))))))))))))))))))

private def certsShard0_c30_H1 : List (Dom4 × HTree) :=
  []

private theorem certsShard0_c30_G1 :
    checkHTreeG certsShard0_c30_H1 certsShard0_c30_D1 certsShard0_c30_T1 = true := by
  decide +kernel

private theorem certsShard0_c30_ok1 :
    checkHTree certsShard0_c30_D1 (graft certsShard0_c30_H1 certsShard0_c30_T1) = true :=
  checkHTreeG_graft (holes := certsShard0_c30_H1) trivial _ _ certsShard0_c30_G1

private def certsShard0_c30_T0 : HTree :=
  (.triStar 2 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 1 (.triStar 2 0 (.triStar 2 2 (.triStar 3 1 (.triStar 3 2 (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 9 0x125544c63cb245 (.erase10 2 1 7 23 0 9 0x166985cc28e207 (.erase10 2 1 12 22 0 8 0x5da6161ce308 (.failExc10 3 1 9 0x167194c744a244 (.erase10 3 0 6 27 1 9 0x1275b54e3502c6 (.erase10 3 0 13 18 1 8 0x6dd55219034b (.failExc10 4 1 9 0x1775854c40b203 (.failExc10 5 0 9 0x1b71a60d44e202 (.splitEdge 6 21 .skip (.triStar 21 1 (.erase10 3 0 6 26 3 8 0x49a55034e2c6 (.erase10 3 0 6 29 2 8 0x49a74d2d0386 (.erase10 3 0 6 29 3 7 0xe2dd49a546 (.erase10 3 0 11 26 1 7 0x103526952c6 (.erase10 3 0 11 26 3 8 0x6d235068e2c6 (.triStar 11 2 (.erase10 2 1 7 22 3 9 0xa6571d639821a (.triStar 7 0 (.erase10 2 1 7 23 2 9 0x1961730a39a1c8 (.erase10 2 1 7 24 0 5 0x1721a607 (.erase10 2 1 7 24 3 5 0x1621a607 (.erase10 2 1 7 25 0 8 0x65660c38a207 (.erase10 2 1 8 22 0 7 0xe657218587 (.erase10 2 1 8 22 2 6 0x60c58e207 (.erase10 2 1 8 23 0 5 0x17396207 (.erase10 2 1 10 22 2 4 0x58e288 (.erase10 2 1 10 22 3 4 0x58a207 (.triStar 22 0 (.erase10 2 1 10 23 3 6 0x3985ca587 (.erase10 2 1 12 23 3 6 0x5ce30a207 (.triStar 23 0 (.erase10 2 1 14 23 0 5 0x1758e207 (.erase10 2 1 14 23 3 4 0x5ce288 (.triStar 23 2 (.erase10 2 1 14 24 3 4 0x60e307 (.triStar 24 2 (.failContra10 3 0 6 0x7553902c6)))))))))))))))))))))))))))) .skip (.erase10 3 0 6 29 1 8 0x69574d40e2c6 (.erase10 3 0 11 26 2 7 0x1b69534e18b (.erase10 3 0 13 26 3 8 0x6dd68b19038d (.erase10 5 2 10 18 1 6 0x4952ca184 (.erase10 4 0 15 25 2 7 0x1448d1993ca (.erase10 4 0 15 27 3 9 0xd44f6d4712299 (.erase10 4 0 17 18 1 7 0x1b48f346291 (.erase10 5 2 10 21 3 4 0x54a184 (.splitEdge 6 18 .skip (.deadRow 1000) .skip (.erase10 3 0 6 26 1 7 0xd2db692546 (.erase10 3 0 6 26 2 7 0x102dd692546 (.erase10 3 0 6 27 2 7 0x1b48d4152c6 (.erase10 3 0 6 29 2 6 0x35a550746 (.erase10 3 0 11 26 3 6 0x69034e2c6 (.erase10 3 0 11 27 2 6 0x35d6da2c6 (.erase10 3 0 11 29 3 7 0xd49d6952c6 (.erase10 3 0 13 21 2 5 0x122d5346 (.erase10 3 0 13 21 3 6 0x6d054d2c6 (.triStar 21 1 (.triStar 13 2 (.erase10 2 1 8 22 0 8 0x28e21765859a (.erase10 2 1 10 23 3 8 0x30829a599617 (.erase10 2 1 14 22 0 8 0x61a58c28720e (.erase10 3 0 13 27 1 6 0x6dd40d2c6 (.erase10 2 2 16 28 0 7 0x1b71140d103 (.erase10 2 2 17 29 0 7 0x1b75140d103 (.erase10 3 0 13 29 3 6 0x74e40d2c6 (.erase10 2 2 13 28 1 5 0x1c41d44d (.erase10 2 2 16 28 3 4 0x710343 (.triStar 28 1 (.erase10 3 0 11 18 3 6 0x49b40b346 (.erase10 3 0 14 21 1 5 0x1a55238b (.erase10 3 0 14 21 3 4 0x54e34b (.triStar 21 2 (.erase10 2 1 7 22 3 8 0x5d858c2881ce (.triStar 22 0 (.erase10 2 1 7 23 3 8 0x2195c739a616 (.triStar 7 2 (.triStar 23 0 (.erase10 2 1 8 22 3 5 0x1628e207 (.erase10 2 1 8 26 3 5 0xa696207 (.erase10 2 1 10 26 3 6 0x68c38a207 (.erase10 2 1 12 26 0 5 0x1a5cc207 (.erase10 2 1 12 26 3 4 0x68c287 (.triStar 12 2 (.failContra10 3 0 4 0x690346)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def certsShard0_c30_H0 : List (Dom4 × HTree) :=
  [(certsShard0_c30_D1, graft certsShard0_c30_H1 certsShard0_c30_T1)]

private theorem certsShard0_c30_G0 :
    checkHTreeG certsShard0_c30_H0
      (initModelDomK ⟨4, 0, 0, [1, 3, 4, 11], [0, 11, 13, 3]⟩) certsShard0_c30_T0 = true := by
  decide +kernel

/-- Every model of `modelsShard0_c30` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c30_ok :
    ∃ ts, checkModelList modelsShard0_c30 ts = true :=
  ⟨[graft certsShard0_c30_H0 certsShard0_c30_T0],
    checkModelList_singleton_graft (holes := certsShard0_c30_H0) (top := certsShard0_c30_T0) certsShard0_c30_G0
      ⟨certsShard0_c30_ok1, trivial⟩⟩

private theorem certsShard0_c31_g0_ok :
    ∃ ts, checkModelList modelsShard0_c31_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 9 0x125544cb18f245 (.erase10 2 1 7 22 0 9 0x1761668c28e207 (.erase10 2 1 7 25 3 9 0x1665868c28e207 (.erase10 2 1 7 26 2 8 0x59868c28e207 (.erase10 2 1 8 24 3 7 0x72195d6698 (.erase10 2 1 10 22 3 9 0x1759a60c1ce288 (.erase10 2 1 10 23 0 8 0x59760c1ce288 (.erase10 2 2 13 28 1 7 0x1d71140d103 (.erase10 2 2 17 28 3 4 0x711344 (.triStar 17 1 (.failExc10 3 0 10 0x6d449918e2d035c (.failContra10 3 1 8 0x5d51d1258284))))))))))))))))))))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1551349038d184 (.failContra10 2 2 6 0x75b307143))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1551349038d184 (.failContra10 2 2 6 0x75c307143))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1551349038d184 (.failContra10 2 2 6 0x75b307143)))
  ], by decide +kernel⟩

private theorem certsShard0_c31_g1_ok :
    ∃ ts, checkModelList modelsShard0_c31_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.failExc10 2 1 9 0x1a6585d030a244 (.failContra10 2 2 6 0x71b388143))),
    (.triStar 4 1 (.failExc10 2 1 9 0x1a6585d030a244 (.failContra10 2 2 6 0x71b388143))),
    (.triStar 4 1 (.failExc10 2 1 9 0x1a6585d030a244 (.failContra10 2 2 6 0x71b388143))),
    (.triStar 3 1 (.failExc10 2 1 9 0x1a6585d12c9203 (.failContra10 2 2 6 0x71b3c7144)))
  ], by decide +kernel⟩

private theorem certsShard0_c31_g2_ok :
    ∃ ts, checkModelList modelsShard0_c31_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 1 9 0x1a6585d12c9203 (.failContra10 2 2 6 0x71b3c7144))),
    (.triStar 3 1 (.failExc10 2 1 9 0x1a6585d12c9203 (.failContra10 2 2 6 0x71b3c7144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 2 6 0x75b44f144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 2 6 0x75b44f144)))
  ], by decide +kernel⟩

private theorem certsShard0_c31_g3_ok :
    ∃ ts, checkModelList modelsShard0_c31_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 2 6 0x75b44f144))),
    (.triStar 2 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 6 2 (.triStar 2 0 (.failExc10 2 0 6 0x487185103 (.erase10 2 1 8 20 2 7 0x154ca314248 (.erase10 2 1 8 20 3 8 0x5955ca309214 (.erase10 2 1 8 22 3 7 0x1359428b248 (.erase10 2 1 8 23 0 8 0x4d45cb28c248 (.erase10 2 1 9 19 2 5 0x174ca248 (.erase10 2 1 9 19 3 5 0x174ca248 (.erase10 2 1 9 22 2 5 0x16513248 (.erase10 2 1 9 22 3 4 0x593248 (.triStar 22 0 (.erase10 2 1 10 19 2 5 0x164ca248 (.erase10 2 1 10 20 0 5 0x144ca248 (.erase10 2 1 10 20 2 5 0x144ca248 (.erase10 2 1 11 19 3 6 0x4cc2ca248 (.erase10 2 1 11 20 2 5 0x144cb248 (.erase10 2 1 11 20 3 4 0x50b288 (.triStar 20 0 (.erase10 2 1 12 19 0 5 0x14313248 (.erase10 2 1 12 19 3 4 0x4cc2ca (.triStar 12 2 (.failExc10 3 0 6 0x4cd3ca202 (.failContra10 3 1 6 0x48e2c91c4)))))))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 8 0x4d454c2ca209)))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 9 0x1351558b28920c)))))
  ], by decide +kernel⟩

private theorem certsShard0_c31_g4_ok :
    ∃ ts, checkModelList modelsShard0_c31_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 8 0x51654b28920c)))))),
    (.triStar 2 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 6 2 (.triStar 2 0 (.failExc10 2 0 6 0x487185103 (.erase10 2 1 8 19 0 7 0x155cb293308 (.erase10 2 1 8 19 3 9 0x165172ca253308 (.triStar 19 2 (.erase10 2 1 8 20 3 7 0x144cb24c288 (.triStar 8 2 (.erase10 2 1 8 22 3 7 0x92975954c8 (.triStar 8 0 (.erase10 2 1 9 19 3 4 0x4cc248 (.erase10 2 1 9 20 2 4 0x513289 (.erase10 2 1 9 20 3 5 0x144ca248 (.triStar 20 0 (.erase10 2 1 9 23 2 5 0x17293248 (.erase10 2 1 9 23 3 4 0x5d3248 (.erase10 2 1 10 22 2 4 0x594289 (.erase10 2 1 10 23 2 5 0x1750a248 (.erase10 2 1 11 19 3 6 0x4cc2ca248 (.triStar 19 0 (.erase10 2 1 11 22 2 5 0x164cb248 (.erase10 2 1 11 22 3 4 0x58b288 (.triStar 22 0 (.erase10 2 1 11 23 3 6 0x5cc2ca248 (.erase10 2 1 12 20 2 5 0x153142c8 (.erase10 2 1 12 23 0 5 0x1750c248 (.erase10 2 1 12 23 3 4 0x5cc2ca (.triStar 12 2 (.failExc10 3 0 6 0x5cf34a202 (.failContra10 3 1 6 0x48e2c91c4)))))))))))))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.failExc10 2 0 6 0x487185103 (.erase10 2 1 8 19 2 10 0x5d45954cc2ca248 (.erase10 2 1 8 20 0 8 0x5564ca2c9508 (.erase10 2 1 8 20 2 8 0x5d550b30a248 (.erase10 2 1 8 21 2 7 0x135542ca248 (.erase10 2 1 8 22 2 7 0x1559430b248 (.erase10 2 1 9 19 0 8 0x28b556513248 (.erase10 2 1 9 19 2 7 0x1455330a248 (.erase10 2 1 9 22 3 5 0x16513248 (.erase10 2 1 10 19 2 5 0x14293248 (.erase10 2 1 10 20 3 5 0x144ca248 (.erase10 2 1 11 20 3 6 0x50c2ca248 (.failExc10 3 0 5 0x154ca202 (.failContra10 3 1 5 0x1650b244))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 8 0x5544cc2482ca))))))
  ], by decide +kernel⟩

private theorem certsShard0_c31_g5_ok :
    ∃ ts, checkModelList modelsShard0_c31_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 8 0x5974cc24828b)))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 9 0x174d650b20c24a))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 9 0x174d650a20c24b)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c31` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c31_ok :
    ∃ ts, checkModelList modelsShard0_c31 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c31_g0_ok) certsShard0_c31_g1_ok) certsShard0_c31_g2_ok) certsShard0_c31_g3_ok) certsShard0_c31_g4_ok) certsShard0_c31_g5_ok

private theorem certsShard0_c32_g0_ok :
    ∃ ts, checkModelList modelsShard0_c32_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 3 1 (.triStar 5 2 (.triStar 6 2 (.triStar 5 1 (.triStar 6 1 (.triStar 2 0 (.failExc10 2 0 6 0x487185103 (.erase10 2 1 8 20 2 7 0x1550c2c9288 (.erase10 2 1 8 20 3 8 0x4d550c2c9288 (.erase10 2 1 8 21 3 9 0x92ca5d6513548 (.erase10 2 1 8 22 2 8 0x4d654c24b288 (.erase10 2 1 8 22 3 8 0x593517289308 (.triStar 22 0 (.erase10 2 1 9 19 2 4 0x5894c8 (.erase10 2 1 9 19 3 5 0x17293248 (.erase10 2 1 10 19 3 7 0x1358c2ca248 (.erase10 2 1 11 19 2 5 0x142d3248 (.erase10 2 1 11 19 3 5 0x142d3248 (.triStar 19 0 (.erase10 2 2 13 24 1 10 0x7196da61140f38d (.erase10 2 2 13 25 0 8 0x69b60f40e64d (.erase10 2 2 13 25 1 8 0x71a65044f38d (.erase10 2 2 13 26 1 7 0x1869940f38d (.erase10 2 2 13 28 0 7 0x1871a4113cd (.erase10 2 2 14 24 0 8 0x3d069b65838d (.erase10 2 2 14 28 1 5 0xf71838d (.erase10 2 2 14 28 3 5 0xf71838d (.triStar 28 0 (.failExc10 3 0 5 0x154ca202 (.failContra10 3 1 6 0x48938b1c6))))))))))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 6 2 (.triStar 3 2 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 8 0x5174c920c2ca)))))))),
    (.triStar 2 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 5 2 (.triStar 6 2 (.triStar 3 2 (.triStar 4 2 (.triStar 2 0 (.failExc10 2 0 6 0x487185103 (.erase10 2 1 8 19 0 7 0x1755330b288 (.erase10 2 1 8 19 3 8 0x50c2d754a4c8 (.triStar 8 2 (.erase10 2 1 8 20 2 7 0x144cc2c9288 (.erase10 2 1 8 20 3 5 0xc5544c8 (.erase10 2 1 8 22 3 6 0x5d6289308 (.erase10 2 1 8 23 2 7 0x145cc2892c8 (.erase10 2 1 9 19 2 5 0x172894c8 (.erase10 2 1 9 19 3 7 0xa2565544c8 (.erase10 2 1 10 20 0 5 0x144ca248 (.erase10 2 1 10 20 3 6 0x2d44ca248 (.triStar 20 2 (.erase10 2 1 11 19 3 5 0x142d3248 (.triStar 19 0 (.erase10 2 2 13 24 0 8 0x6da6113903cd (.erase10 2 2 14 25 1 5 0xf65838d (.erase10 2 2 14 25 3 5 0xf65838d (.triStar 25 0 (.failExc10 3 0 6 0x5cf34a202 (.failContra10 3 1 6 0x48938b1c6))))))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 8 0x55458b24830a))))))
  ], by decide +kernel⟩

private theorem certsShard0_c32_g1_ok :
    ∃ ts, checkModelList modelsShard0_c32_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 0 6 0x487185103 (.failContra10 2 1 9 0x155135ca24c2c8)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c32` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c32_ok :
    ∃ ts, checkModelList modelsShard0_c32 ts = true :=
  checkModelList_exists_append (certsShard0_c32_g0_ok) certsShard0_c32_g1_ok

end ClassicalSchur.TriangleRamseyFour62
