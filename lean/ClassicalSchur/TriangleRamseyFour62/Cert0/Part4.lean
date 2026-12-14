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
# Mode-1 refutation certificates, shard 0, part 4 (chunks 21 to 26, 51 models, 1109 `HTree` nodes)

Each theorem `certsShard0_cK_ok` checks the models of `modelsShard0_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard0_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard0_c21_g0_ok :
    ∃ ts, checkModelList modelsShard0_c21_g0 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 2 (.triStar 5 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 8 0x18f4954cd505 (.failContra10 2 1 8 0x61758b20e283))))))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x144954c918f345 (.failContra10 2 1 7 0xb617299583)))),
    (.failExc10 3 0 9 0x1b49d68c190385 (.failContra10 3 1 9 0x1959c4ca1d1244)),
    (.triStar 2 0 (.triStar 3 2 (.triStar 5 2 (.triStar 2 1 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 2 9 0x1a75c6d020f284 (.erase10 2 0 6 18 1 9 0x165524d12c9386 (.erase10 2 0 6 18 2 9 0x155124d12ce246 (.erase10 2 0 6 19 2 7 0xe256512193 (.erase10 2 0 6 22 2 7 0x1258b253386 (.erase10 2 0 9 18 2 7 0x144932ce246 (.erase10 2 0 9 21 1 8 0x5955132ce189 (.erase10 2 0 11 18 2 7 0x154ce2c9486 (.erase10 2 0 11 20 1 6 0x49438b189 (.erase10 2 0 11 20 3 8 0x4d251138b246 (.triStar 11 2 (.failExc10 3 0 8 0x18c55b597385 (.failContra10 3 1 6 0x70950a102)))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c21_g1_ok :
    ∃ ts, checkModelList modelsShard0_c21_g1 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 1 (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 2 9 0x1a75c6c840f284 (.erase10 2 0 6 21 2 9 0x125544d12ce246 (.erase10 2 0 17 18 2 8 0x5544d2191389 (.failExc10 3 0 9 0x1275850640e305 (.erase10 3 2 8 25 0 9 0x1a65758f34b207 (.erase10 3 2 13 26 0 8 0x65a5d620d2c7 (.failExc10 4 2 9 0x195d44cd3891c2 (.failExc10 5 0 9 0x156d75912ca1c3 (.splitEdge 6 20 .skip .skip (.triStar 20 2 (.erase10 2 0 6 19 1 7 0x1651338b246 (.erase10 2 0 6 19 3 5 0x151944d2 (.triStar 6 2 (.erase10 2 0 6 21 1 8 0x5544cb44e246 (.erase10 2 0 6 22 3 8 0x49651124e2c6 (.triStar 6 1 (.erase10 2 0 9 18 1 8 0x5124cb44e246 (.erase10 2 0 9 22 3 7 0xb452593246 (.erase10 2 0 11 18 2 5 0x124492c6 (.erase10 2 0 11 19 3 4 0x4cb246 (.erase10 2 0 11 21 2 7 0x1551138b246 (.erase10 2 0 14 19 3 6 0x4cb44e246 (.erase10 2 0 14 21 1 4 0x554386 (.erase10 2 0 14 22 2 7 0x1245638b246 (.erase10 2 0 14 22 3 4 0x593389 (.triStar 14 1 (.erase10 2 0 17 21 2 5 0x15393446 (.erase10 3 1 9 21 3 5 0x154d1242 (.triStar 21 2 (.erase10 2 0 11 18 1 5 0x123912c9 (.erase10 2 0 11 19 2 4 0x4d22c6 (.triStar 19 1 (.erase10 2 0 11 21 3 6 0x54e44b246 (.triStar 21 1 (.failContra10 3 2 7 0x1c64d2161cb)))))))))))))))))))))))))) (.erase10 2 0 6 19 2 8 0x5944d138b246 (.erase10 2 0 14 22 1 7 0x1559444b18e (.erase10 2 0 17 22 3 8 0x55358e18b251 (.erase10 5 1 15 18 2 6 0x4943ce184 (.erase10 4 0 10 18 2 9 0x1561c49118c28f (.erase10 4 0 12 21 3 9 0x1128c6156dc3d2 (.erase10 4 0 12 28 1 6 0x55228c3dc (.erase10 5 1 15 20 3 4 0x50f184 (.splitEdge 6 18 .skip .skip (.triStar 6 2 (.triStar 18 2 (.erase10 2 0 6 22 3 6 0x25358e486 (.erase10 2 0 9 18 2 7 0x164d1386252 (.erase10 2 0 9 21 2 7 0xe1895954d4 (.erase10 2 0 11 18 3 6 0x51324b486 (.erase10 2 0 11 21 3 7 0x1355238b189 (.erase10 2 0 17 19 2 7 0x1348b44e246 (.erase10 2 0 17 21 3 5 0x6553449 (.triStar 17 2 (.erase10 4 0 6 24 3 8 0x6154913cc286 (.erase10 4 0 12 18 3 7 0x154913cc286 (.erase10 4 0 15 21 2 5 0x1548a18f (.erase10 4 0 15 24 1 5 0x151983cc (.erase10 4 0 17 24 3 7 0x1848a44f306 (.erase10 4 0 17 28 2 5 0x1549119c (.erase10 5 1 14 28 3 4 0x70e182 (.splitEdge 6 19 .skip (.erase10 2 0 9 18 1 6 0x4d244e246 (.erase10 2 0 11 18 1 4 0x48e2c9 (.triStar 18 2 (.triStar 21 1 (.erase10 2 0 17 18 3 6 0x49138b246 (.triStar 18 1 (.triStar 17 1 (.triStar 18 2 (.erase10 3 2 8 22 0 9 0x1a71758d3c81cb (.erase10 3 2 8 23 0 8 0x7165cd3cb1c8 (.erase10 3 2 13 28 3 8 0x65770b20f1cd (.erase10 4 0 15 21 3 4 0x54f30a (.triStar 21 1 (.erase10 3 2 7 26 0 9 0x1c69758d3cb207 (.erase10 3 2 11 26 0 8 0x69758f3481cb (.erase10 3 2 15 25 3 8 0x69759934f207 (.erase10 4 0 15 24 3 4 0x6113cc (.triStar 24 2 (.triStar 20 0 (.erase10 3 2 7 28 0 5 0x1935c1cf (.erase10 3 2 8 28 0 7 0x1770d2cf207 (.erase10 3 2 11 28 3 6 0x70d2073cb (.triStar 28 0 (.failContra10 4 1 4 0x75a2c5)))))))))))))))))))))))) .skip (.erase10 2 0 6 21 3 6 0x392553246 (.triStar 6 1 (.triStar 21 2 (.triStar 21 1 (.triStar 6 2 (.triStar 17 1 (.erase10 3 2 7 26 0 8 0x3cb1d971a5d6 (.erase10 3 2 15 25 3 8 0x3473da59c5d9 (.erase10 4 0 10 18 3 4 0x48f30a (.erase10 4 0 10 28 3 5 0x1c312286 (.triStar 10 1 (.erase10 3 2 8 28 3 9 0x195d670d3cb207 (.erase10 3 2 13 22 0 7 0x1c5881cd2cf (.erase10 3 2 13 23 0 5 0x1a58d1d7 (.erase10 4 0 12 28 3 6 0x7113cc286 (.triStar 12 2 (.triStar 14 0 (.erase10 3 2 7 22 3 7 0x87193561d7 (.erase10 3 2 11 25 1 7 0x1958f3481cb (.erase10 3 2 15 22 3 6 0x64858f2c7 (.triStar 15 0 (.erase10 4 0 17 28 3 4 0x711306 (.triStar 17 1 (.erase10 3 2 7 25 0 5 0x193cb707 (.erase10 3 2 8 22 0 7 0x1958f34b207 (.failContra10 4 1 4 0x590205)))))))))))))))))))))))))))))))))))))))))))) (.erase10 2 0 6 19 1 8 0x44b5925094c6 (.erase10 2 0 6 22 1 4 0x5944c6 (.erase10 2 0 6 22 2 5 0x11593486 (.erase10 2 0 9 18 1 8 0x51649138b246 (.erase10 2 0 9 20 3 5 0x122544c6 (.erase10 2 0 9 22 2 5 0x122c9586 (.erase10 2 0 9 22 3 6 0x59138b246 (.triStar 9 1 (.erase10 2 0 11 19 3 6 0x48e4cb246 (.erase10 2 0 11 20 3 6 0x51138b246 (.erase10 2 0 17 19 3 6 0x4cb44e246 (.triStar 19 2 (.triStar 17 1 (.erase10 3 1 9 21 2 5 0x154d1242 (.erase10 2 0 9 18 3 5 0x15491246 (.erase10 2 0 11 20 2 5 0x1448b246 (.triStar 20 1 (.failContra10 3 2 6 0x5973cd1cb))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x512206103 (.failContra10 2 1 9 0x185d62ca315245))),
    (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x49454d2463c5 (.failContra10 2 1 9 0x185995ca1ce2c4)))),
    (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x55350d2463c5 (.failContra10 2 1 9 0x1759960a1ce2c4))))
  ], by decide +kernel⟩

private theorem certsShard0_c21_g2_ok :
    ∃ ts, checkModelList modelsShard0_c21_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.triStar 3 2 (.triStar 5 0 (.failExc10 2 0 8 0x55348d2463c5 (.failContra10 2 1 8 0x1ce5d960b584)))))),
    (.failExc10 2 0 9 0x1455218d2533c5 (.failContra10 2 1 9 0x195d858a1ce2c4))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c21` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c21_ok :
    ∃ ts, checkModelList modelsShard0_c21 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard0_c21_g0_ok) certsShard0_c21_g1_ok) certsShard0_c21_g2_ok

private theorem certsShard0_c22_g0_ok :
    ∃ ts, checkModelList modelsShard0_c22_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 2 2 (.triStar 3 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 2 7 0xf21c6da284 (.erase10 2 0 6 18 1 8 0x592513251386 (.erase10 2 0 6 18 3 10 0x5564944cb251386 (.triStar 18 2 (.erase10 2 0 6 19 3 8 0x59448944e4c6 (.triStar 6 2 (.erase10 2 0 6 20 1 6 0x594389446 (.erase10 2 0 6 21 3 8 0x2c955648e4c6 (.triStar 6 1 (.erase10 2 0 9 18 1 6 0x24e513486 (.erase10 2 0 9 19 2 5 0x143894c6 (.erase10 2 0 9 20 2 5 0x14393246 (.erase10 2 0 9 21 3 7 0x154d138b246 (.triStar 21 2 (.erase10 2 0 14 18 3 5 0x16392246 (.failExc10 3 0 6 0x7104ce485 (.failContra10 3 1 7 0x1a50844a242))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 1 (.triStar 3 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 4 2 (.failExc10 2 2 9 0x1d71b6903ca204 (.erase10 2 0 6 20 3 8 0x49350e2c9446 (.erase10 2 0 9 21 2 7 0x124d1195389 (.erase10 2 0 11 20 1 9 0x164933891912d4 (.erase10 2 0 11 22 2 8 0x59550919138b (.erase10 2 0 14 18 3 7 0x1349424644e (.erase10 2 0 14 20 3 6 0x50b24644e (.triStar 20 1 (.erase10 2 0 14 22 1 7 0xb25349650e (.failExc10 3 0 8 0x18c39a597545 (.failContra10 3 1 9 0x1b71220a254442)))))))))))))))))),
    (.triStar 2 0 (.triStar 4 0 (.triStar 3 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 2 1 (.triStar 4 2 (.failExc10 2 2 7 0x1c68f21d284 (.erase10 2 0 6 18 1 6 0x512389446 (.erase10 2 0 6 18 2 9 0x1551648b251386 (.erase10 2 0 6 19 2 7 0x11394593192 (.erase10 2 0 6 19 3 9 0x144d648b251386 (.triStar 6 1 (.triStar 19 1 (.erase10 2 0 6 20 2 6 0x594391486 (.erase10 2 0 6 21 1 6 0x395511486 (.erase10 2 0 6 21 3 5 0x161954d2 (.erase10 2 0 9 18 2 8 0x51348e44b246 (.erase10 2 0 9 19 3 8 0x59349138b246 (.triStar 19 2 (.failExc10 3 0 7 0x1755038c185 (.failContra10 3 1 7 0x1d48844a242))))))))))))))))))))))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 3 0 9 0x1d49851018e305 (.failContra10 3 1 7 0x1b55a211282))))
  ], by decide +kernel⟩

private theorem certsShard0_c22_g1_ok :
    ∃ ts, checkModelList modelsShard0_c22_g1 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 4 2 (.failExc10 3 0 9 0x1475849018e305 (.failContra10 3 1 7 0x1b4dc211282)))),
    (.failExc10 2 0 9 0x1449518f353245 (.failContra10 2 1 9 0x1961758e2ca1c4)),
    (.triStar 2 0 (.triStar 2 1 (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 9 0x1865a5cc3481c5 (.erase10 2 0 14 18 2 9 0x111895954d448e (.erase10 2 0 17 18 1 10 0x55649350b24644e (.failExc10 3 2 9 0x185545cd24e1c2 (.erase10 3 0 6 18 3 8 0x28c19b69649d (.erase10 2 0 6 19 2 10 0x55648b2515064ce (.erase10 2 0 9 19 2 6 0x55218e253 (.erase10 2 0 11 22 2 8 0x4965112462ce (.erase10 2 0 17 21 1 7 0x1255324644e (.erase10 3 0 6 22 2 9 0x1130669259b3dd (.erase10 2 0 6 21 3 6 0x386496553 (.erase10 2 0 9 18 1 6 0x59348e246 (.erase10 2 0 9 19 1 7 0x164d12ce246 (.erase10 2 0 11 18 1 7 0x144d24462c9 (.erase10 2 0 11 21 1 7 0x124d11952c9 (.erase10 2 0 11 22 3 7 0x154913962c6 (.triStar 11 1 (.erase10 2 0 14 22 3 5 0x1624e2c6 (.triStar 14 2 (.failContra10 3 0 8 0x49d58a44f18c))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1764c3481c5 (.erase10 2 0 6 19 3 8 0x4935512c918e (.erase10 2 0 6 20 2 8 0x5125512c918e (.erase10 2 0 9 19 3 9 0x111965124ce255 (.erase10 2 0 9 22 2 8 0x5164d22c6389 (.erase10 2 0 11 18 1 7 0x1355218b24e (.erase10 2 0 11 20 3 7 0x1251518b24e (.erase10 2 0 11 22 3 7 0x92d64d2395 (.erase10 2 0 14 19 1 6 0x5132c918e (.erase10 2 0 14 20 1 6 0x5132c918e (.erase10 2 0 14 22 1 6 0x5932c918e (.erase10 2 0 14 22 2 6 0x5932c918e (.failExc10 3 2 7 0x1854d1ce242 (.erase10 3 0 6 26 3 8 0x75a6d128c18f (.erase10 3 0 6 27 1 6 0x6d128f306 (.erase10 3 0 10 18 3 7 0x1a49b18c28f (.erase10 3 0 12 18 3 7 0x631d6966d2 (.erase10 3 0 12 22 1 7 0x1a59244f18c (.erase10 3 0 15 22 1 4 0x75b58f (.erase10 3 0 17 22 3 7 0x126d629130f (.erase10 2 0 6 18 3 7 0x165112d218e (.triStar 18 2 (.triStar 26 1 (.triStar 19 2 (.erase10 2 0 6 20 3 5 0xb594386 (.triStar 6 1 (.triStar 20 2 (.erase10 2 0 17 18 3 6 0x49138b246 (.failContra10 3 0 6 0x4913cc286)))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c22_g2_ok :
    ∃ ts, checkModelList modelsShard0_c22_g2 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1a6173481c5 (.erase10 2 0 6 18 2 10 0x5954d25112c918e (.erase10 2 0 6 22 3 10 0x5564d25112ce246 (.erase10 2 0 9 22 1 8 0x4d65112c6389 (.erase10 2 0 11 18 3 9 0xb2463965544d2 (.erase10 2 0 14 21 1 8 0x55349444918e (.erase10 2 0 17 20 1 8 0x4d250b44918e (.failExc10 3 2 7 0x175133891c2 (.erase10 3 0 6 21 1 8 0x28f19b65549c (.erase10 3 0 6 25 1 10 0x6d549c44a3cc646 (.erase10 3 0 6 27 2 9 0x1549b6513ca306 (.erase10 3 0 6 28 2 9 0x1549971128f306 (.erase10 3 0 10 18 2 9 0x156527113cc286 (.erase10 3 0 10 25 3 8 0x6dc6513cc286 (.erase10 3 0 12 18 1 7 0x1971228f306 (.erase10 3 0 12 21 2 5 0x649954c (.erase10 3 0 12 21 3 5 0x649954c (.triStar 12 1 (.failExc10 4 1 7 0x1c4d93cc243 (.failContra10 4 2 5 0x15511382)))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c22` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c22_ok :
    ∃ ts, checkModelList modelsShard0_c22 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard0_c22_g0_ok) certsShard0_c22_g1_ok) certsShard0_c22_g2_ok

private theorem certsShard0_c23_g0_ok :
    ∃ ts, checkModelList modelsShard0_c23_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 9 0x195d868c1cd205 (.erase10 2 0 6 18 2 8 0x4954d12c918e (.erase10 2 0 6 19 2 8 0x59444b4ce189 (.erase10 2 0 6 20 3 8 0x55444b4c9386 (.erase10 2 0 6 21 3 7 0x154d12c9386 (.erase10 2 0 6 22 2 7 0x112d4593246 (.erase10 2 0 9 21 1 5 0x16246553 (.erase10 2 0 11 19 1 4 0x4ce2c9 (.erase10 2 0 11 19 2 6 0x4d138b246 (.erase10 2 0 14 18 2 7 0x144912464ce (.erase10 2 0 14 22 1 5 0x161954ce (.erase10 2 0 17 18 3 8 0x49544b253386 (.erase10 2 0 17 19 2 4 0x4d138b (.erase10 2 0 17 22 1 5 0x162464d1 (.erase10 2 0 17 22 3 5 0x162464d1 (.triStar 22 2 (.failExc10 3 2 7 0x174cd1ce242 (.erase10 3 0 6 18 3 8 0x49c6d128c3c6 (.triStar 18 1 (.erase10 2 0 9 22 3 6 0x58e2d1246 (.triStar 9 1 (.erase10 2 0 11 22 3 7 0x1239644b246 (.failExc10 4 0 4 0x58d2c6 (.failContra10 4 1 7 0x137073cc243)))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1a5cd3081c5 (.erase10 2 0 6 21 2 8 0x5525112c918e (.erase10 2 0 6 22 3 8 0x4965112c918e (.erase10 2 0 9 21 2 7 0x63964d5254 (.erase10 2 0 9 22 3 9 0x1349644b19424e (.erase10 2 0 11 18 1 7 0x1651218b24e (.erase10 2 0 11 21 3 7 0x92d5592394 (.erase10 2 0 14 19 1 6 0x2564d2394 (.erase10 2 0 14 21 1 4 0x55348e (.erase10 2 0 14 21 2 8 0x5525112c624e (.erase10 2 0 17 20 2 6 0x50b191389 (.erase10 2 0 17 21 3 6 0x54b24644e (.failExc10 3 2 7 0x1750d3891c2 (.erase10 3 0 6 25 1 8 0x49d71944c18f (.erase10 3 0 10 18 3 9 0xc28655949c3dd (.erase10 3 0 12 18 3 8 0x7194912863cc (.erase10 3 0 12 29 1 8 0x55244a74f306 (.erase10 3 0 15 21 2 7 0x1265544630f (.erase10 3 0 17 18 1 8 0x55c48c28644f (.erase10 2 0 6 21 1 8 0x49550b44918e (.erase10 2 0 9 18 2 6 0x48b191389 (.erase10 2 0 9 21 3 6 0x5512ce246 (.erase10 2 0 17 21 1 5 0x122d5191 (.triStar 21 2 (.erase10 3 0 6 28 2 8 0x49954a30f706 (.erase10 3 0 10 25 3 7 0x1c65118f30a (.erase10 3 0 10 29 1 7 0x1564c3ca746 (.erase10 2 2 10 28 3 5 0x1d70f283 (.triStar 28 1 (.triStar 10 2 (.erase10 2 0 6 18 2 5 0x122512c6 (.erase10 2 0 6 20 3 5 0x14491246 (.triStar 20 2 (.erase10 2 0 9 18 1 4 0x4912c9 (.erase10 2 0 11 21 1 4 0x5522c9 (.erase10 2 2 16 29 3 6 0x7503ca103 (.triStar 29 1 (.erase10 3 0 10 21 1 5 0x19295486 (.erase10 3 0 10 25 2 4 0x652286 (.erase10 3 0 12 21 2 5 0x1548c286 (.erase10 3 0 12 21 3 5 0x153d1306 (.erase10 3 0 15 18 3 4 0x48f286 (.triStar 18 2 (.erase10 3 0 15 21 3 4 0x54f30a (.erase10 3 0 15 25 3 6 0x6513cc286 (.erase10 3 0 17 25 1 5 0x195513c6 (.erase10 3 0 17 25 3 4 0x65130a (.triStar 17 2 (.failExc10 4 0 6 0x54d40b286 (.failContra10 4 1 5 0x1a1d93c3))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1960d3081c5 (.erase10 2 0 9 20 2 8 0x2c655349424e (.erase10 2 0 11 18 1 9 0x154d449118b24e (.erase10 2 0 11 21 2 7 0x155124492ce (.erase10 2 0 17 19 2 8 0x5524c644b24e (.erase10 2 0 17 20 1 8 0x55350644b24e (.failExc10 3 2 9 0x1961348d3891c2 (.erase10 3 0 6 22 2 10 0x5dd59470c29118f (.erase10 3 0 6 29 1 8 0x51d70c2913c6 (.failExc10 4 0 10 0x59275b2862cd690 (.failContra10 4 1 9 0x195dc4cc1cf243))))))))))))))))))),
    (.triStar 3 2 (.failExc10 2 0 6 0x5133cd144 (.failContra10 2 2 9 0x1d6da40c21c443)))
  ], by decide +kernel⟩

private theorem certsShard0_c23_g1_ok :
    ∃ ts, checkModelList modelsShard0_c23_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 9 0x154d23862d4444 (.failContra10 2 1 6 0x5d6307143))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 8 0x44b55348e504 (.failContra10 2 1 8 0x65760d3081c5)))))),
    (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 9 0x154944d118e2c4 (.failContra10 2 1 8 0x65758d3081c5)))),
    (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 9 0x144954d118e2c4 (.failContra10 2 1 8 0x5d958d3081c5))))
  ], by decide +kernel⟩

private theorem certsShard0_c23_g2_ok :
    ∃ ts, checkModelList modelsShard0_c23_g2 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x154d449118e2c4 (.failContra10 2 1 9 0x1759920d3181c5)),
    (.failExc10 2 0 9 0x154942d1193384 (.failContra10 2 1 9 0x1665760734c205)),
    (.failExc10 3 0 9 0x1549c65118f304 (.failContra10 3 1 9 0x1d61b59020b245)),
    (.triStar 3 2 (.triStar 4 0 (.failExc10 5 0 9 0x175952d11d8204 (.failContra10 5 1 7 0x1c51b3ce242))))
  ], by decide +kernel⟩

private theorem certsShard0_c23_g3_ok :
    ∃ ts, checkModelList modelsShard0_c23_g3 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 1 9 0x195da60c1cd205 (.erase10 2 0 6 18 2 8 0x51349544a386 (.erase10 2 0 6 18 3 9 0x144d54912ca386 (.triStar 6 1 (.triStar 18 1 (.erase10 2 0 6 19 2 9 0x145954d12ca386 (.erase10 2 0 6 20 3 8 0x51349138a2c6 (.triStar 20 2 (.erase10 2 0 6 21 3 7 0x154d12922c6 (.erase10 2 0 10 18 3 8 0x51339148b286 (.triStar 18 2 (.erase10 2 0 10 19 3 6 0x2d64ca486 (.triStar 10 2 (.erase10 2 0 10 21 3 5 0x13395286 (.erase10 2 0 11 19 3 5 0x142d3286 (.erase10 2 0 11 21 2 5 0x133952ca (.erase10 2 0 11 21 3 4 0x5532c6 (.triStar 21 1 (.erase10 2 0 14 19 3 4 0x4ce286 (.triStar 14 2 (.failExc10 3 0 5 0x1640b184 (.failContra10 3 1 8 0x5dc3cc75324a)))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c23` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c23_ok :
    ∃ ts, checkModelList modelsShard0_c23 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c23_g0_ok) certsShard0_c23_g1_ok) certsShard0_c23_g2_ok) certsShard0_c23_g3_ok

private theorem certsShard0_c24_g0_ok :
    ∃ ts, checkModelList modelsShard0_c24_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 1 9 0x185da64c1cd205 (.erase10 2 0 6 18 2 8 0x2ce196553512 (.erase10 2 0 6 18 3 9 0x164d44912ca386 (.triStar 6 1 (.triStar 18 1 (.erase10 2 0 6 19 2 8 0x2ce1965544d2 (.erase10 2 0 6 20 3 7 0x113964d2506 (.erase10 2 0 6 21 3 4 0x5544c6 (.erase10 2 0 10 18 3 8 0x4d449138b286 (.triStar 18 2 (.erase10 2 0 10 19 1 6 0x4d138b286 (.erase10 2 0 10 19 2 5 0x144ce286 (.erase10 2 0 10 22 3 4 0x59348a (.erase10 2 0 11 19 1 6 0x4d138b286 (.erase10 2 0 11 20 2 4 0x5132c6 (.erase10 2 0 11 20 3 5 0x152d4286 (.triStar 20 1 (.triStar 11 1 (.erase10 2 0 14 18 2 5 0x133922ca (.erase10 2 0 14 18 3 5 0x16392286 (.triStar 14 1 (.triStar 18 1 (.erase10 2 0 17 19 1 4 0x4d1286 (.failExc10 3 0 6 0x49054b184 (.failContra10 3 2 5 0x144d1382))))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 10 0x5955132ca44648e (.failContra10 2 1 9 0x186995cc1cd205)))))))),
    (.triStar 5 0 (.failExc10 2 0 9 0x144d238a195445 (.failContra10 2 2 6 0x71b3c9103))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 9 0x1251354e191285 (.erase10 2 1 7 22 0 10 0x6166995c834c1cb (.erase10 2 1 7 25 0 9 0x1869764834c1cb (.erase10 2 1 7 25 2 9 0x1661764d20c1cb (.erase10 2 1 8 25 0 8 0x61764d30b1c8 (.erase10 2 1 8 26 3 8 0x5da64d30b1c8 (.erase10 2 1 12 22 0 8 0x6965c82c764c (.erase10 2 1 12 22 2 8 0x6965c82c764c (.erase10 2 2 9 29 1 7 0x1c7503c9103 (.failExc10 3 2 9 0x185155ce2112c2 (.erase10 3 1 7 19 0 9 0x1c6d94cf30a247 (.erase10 3 1 7 19 2 7 0x1c65324f287 (.erase10 3 1 7 22 2 8 0x24c71b4c7656 (.erase10 3 1 7 27 2 8 0x5936cf30a247 (.erase10 3 1 7 28 2 7 0xf313719587 (.erase10 3 1 9 19 3 8 0x5994cf289307 (.erase10 3 1 9 22 0 5 0x13316247 (.erase10 3 1 9 22 2 7 0xa6d958c247 (.erase10 3 1 9 28 3 6 0x59c3cc247 (.triStar 28 0 (.erase10 2 2 15 29 3 4 0x74f243 (.triStar 29 0 (.failContra10 3 1 7 0x164cf30a247))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c24_g1_ok :
    ∃ ts, checkModelList modelsShard0_c24_g1 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 1 (.triStar 4 1 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 8 0x51354e286445 (.erase10 2 1 7 22 0 9 0x1a5d858d20c1cb (.erase10 2 1 7 23 0 6 0x5cd30b207 (.erase10 2 1 7 23 3 8 0x6165cd20c1cb (.triStar 23 2 (.erase10 2 1 7 24 0 7 0x1760d3082c7 (.erase10 2 1 8 22 0 8 0x6985d634b207 (.erase10 2 1 8 22 2 6 0x5d634b308 (.erase10 2 1 8 23 0 6 0x6162c75c8 (.erase10 2 1 8 25 0 4 0x657588 (.erase10 2 1 11 23 3 5 0x1734b207 (.erase10 2 1 11 25 0 7 0xc1d66585cb (.erase10 2 1 11 26 3 7 0xc6985885cb (.erase10 2 1 12 24 2 6 0x61734c20b (.erase10 2 1 12 25 2 6 0x68864b318 (.erase10 2 1 13 24 0 5 0x1660d2c8 (.erase10 2 1 13 25 3 8 0x69960734858c (.failExc10 3 2 8 0x5183912172c2 (.erase10 3 1 7 22 3 9 0x1949d58f30a247 (.triStar 22 2 (.erase10 2 1 7 25 3 7 0x1958d2cc207 (.triStar 7 0 (.triStar 13 2 (.triStar 25 0 (.erase10 2 1 8 26 0 5 0x1a34b207 (.erase10 2 1 11 26 2 4 0x68b207 (.erase10 2 1 12 25 3 4 0x64c207 (.triStar 25 0 (.erase10 2 1 12 26 3 5 0x1a34c2c7 (.triStar 26 2 (.erase10 3 1 9 18 2 7 0x1258f28c247 (.erase10 3 1 9 22 0 6 0x712309587 (.erase10 3 1 9 28 0 6 0x70a3cc247 (.erase10 2 2 16 28 3 6 0x7103c9103 (.triStar 28 0 (.erase10 3 1 10 18 3 6 0x4963cc289 (.erase10 3 1 10 22 3 6 0x58f30a247 (.erase10 3 1 10 25 3 5 0xf65630a (.triStar 10 2 (.erase10 3 1 12 18 3 4 0x48c287 (.triStar 12 2 (.failExc10 4 0 5 0xe752243 (.failContra10 4 1 5 0x1940f207))))))))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 4 1 (.triStar 2 0 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 8 0x51348e191285 (.erase10 2 1 7 22 3 9 0x196165cd20c1cb (.erase10 2 1 7 23 0 6 0x5cd20c2c7 (.erase10 2 1 7 23 2 6 0x58d5cc2c7 (.erase10 2 1 7 24 2 8 0x69634860b1d7 (.erase10 2 1 7 25 2 8 0x59960d3082c7 (.erase10 2 1 7 26 3 9 0x166983483172c7 (.erase10 2 1 8 23 0 6 0x5cd30b207 (.erase10 2 1 8 26 3 8 0x34b21959a617 (.erase10 2 1 11 22 2 6 0x5982075cb (.erase10 2 1 13 24 3 7 0x1660c20734b (.erase10 2 2 16 28 0 6 0x71d40f244 (.failExc10 3 2 7 0x1550e2c85c2 (.erase10 3 1 7 29 2 6 0x74c28f247 (.erase10 3 1 9 22 2 6 0x1d94c9756 (.erase10 3 1 10 25 0 8 0x59364c28f25d (.erase10 3 1 12 19 3 9 0x1c5993c725328c (.erase10 3 1 12 22 0 7 0x195933c928c (.erase10 2 1 7 22 0 6 0x58d2c8307 (.triStar 22 2 (.erase10 2 1 7 24 3 5 0x162d85c7 (.triStar 7 0 (.triStar 24 0 (.triStar 13 2 (.triStar 24 2 (.erase10 3 1 7 19 2 6 0x3dd64a4c7 (.erase10 3 1 7 19 3 5 0x164cc287 (.triStar 7 0 (.erase10 3 1 9 19 3 7 0x1c4cf30a247 (.erase10 3 1 9 22 3 7 0x164cf30a247 (.erase10 3 1 9 25 2 6 0x64f30a247 (.erase10 3 1 10 22 3 5 0x19289593 (.erase10 3 1 10 28 3 7 0x1c64f253287 (.erase10 3 1 12 28 3 7 0x1c58f2891cc (.erase10 3 1 15 19 2 6 0x4cc3ca247 (.erase10 3 1 15 28 0 4 0x7094cf (.erase10 2 2 9 28 3 6 0x7103c9103 (.triStar 9 0 (.triStar 28 2 (.erase10 2 1 7 26 0 6 0x2da58d307 (.triStar 7 2 (.erase10 3 0 6 26 3 6 0x690346144 (.failExc10 4 0 5 0x182894c3 (.failContra10 4 1 7 0x143da1c6408)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c24` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c24_ok :
    ∃ ts, checkModelList modelsShard0_c24 ts = true :=
  checkModelList_exists_append (certsShard0_c24_g0_ok) certsShard0_c24_g1_ok

private theorem certsShard0_c25_g0_ok :
    ∃ ts, checkModelList modelsShard0_c25_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 2 0 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 7 0xe493455505 (.erase10 2 1 7 22 0 9 0x1765668834c1cb (.erase10 2 1 7 25 2 7 0x1669934c2c7 (.erase10 2 1 7 26 0 6 0x68d20c2c7 (.erase10 2 1 8 24 3 9 0xd30b21759961a (.failExc10 3 2 9 0x164da50e2112c2 (.erase10 3 1 7 21 0 8 0x5d56cf3091ca (.erase10 3 1 7 23 2 6 0x5cf30a247 (.erase10 3 1 7 23 3 7 0x176cf30a1c9 (.erase10 2 1 7 25 3 6 0x2da5cd647 (.erase10 2 1 8 23 0 8 0x6195cc2cd207 (.erase10 2 1 11 23 2 6 0x6573082c7 (.erase10 2 1 12 23 3 5 0x1720c2c7 (.triStar 23 2 (.failContra10 3 1 8 0x55d6cf2891cc)))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 9 0x1551328e192445 (.failExc10 3 2 9 0x1a4d258e2112c2 (.erase10 3 1 7 21 3 9 0x186d574f30a1c9 (.erase10 3 1 7 23 0 9 0x155d86ca24f307 (.erase10 2 1 7 24 2 9 0x1765660834b1cc (.erase10 3 1 7 24 3 8 0x55d60f30a247 (.triStar 7 0 (.erase10 2 1 8 23 0 8 0x597648307358 (.erase10 2 1 8 24 3 4 0x60c207 (.erase10 2 1 11 23 3 9 0x1759920b307358 (.erase10 2 1 11 24 3 6 0x60834c2c7 (.triStar 11 2 (.erase10 2 1 12 23 2 4 0x5c760c (.erase10 2 1 13 23 2 5 0x1721830d (.erase10 3 1 7 21 0 9 0x1b5cc2551ca758 (.erase10 3 1 7 23 2 9 0x176d524f30a607 (.erase10 2 1 8 23 3 6 0x5cd30b207 (.triStar 8 2 (.failContra10 3 1 8 0x6d754c28f247))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 3 2 (.triStar 5 1 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 9 0x1551228e193445 (.erase10 2 1 7 22 3 9 0x1969858834c1cb (.erase10 2 1 7 23 0 8 0x3472da6585d6 (.erase10 2 1 7 23 3 9 0xd1cc2da6585d6 (.triStar 7 2 (.triStar 23 2 (.erase10 2 1 7 24 2 8 0x65660c20d1cb (.erase10 2 1 7 26 0 8 0x65868d20c1cb (.erase10 2 1 8 22 3 7 0x1a61634b207 (.erase10 2 1 8 24 0 8 0x59a60d30b207 (.erase10 2 1 8 25 3 6 0x58c6582c8 (.erase10 2 1 11 23 2 7 0x166173081cb (.erase10 2 1 12 23 0 7 0x165cb20d307 (.erase10 2 1 13 25 3 7 0x176073592c8 (.failExc10 3 2 8 0x49360e44b202 (.erase10 3 0 6 22 2 7 0x1d590346144 (.erase10 3 0 16 22 3 4 0x590184 (.erase10 3 1 7 20 2 8 0x6d468f289307 (.erase10 3 1 7 20 3 8 0x2896d4697307 (.triStar 7 0 (.erase10 3 1 7 28 2 6 0x70c28f247 (.erase10 3 1 7 28 3 7 0x1469c28c247 (.erase10 3 1 9 20 3 4 0x714247 (.triStar 20 2 (.erase10 3 1 9 23 3 7 0x1750f30a247 (.erase10 3 1 9 26 0 5 0x1c31a247 (.erase10 3 1 9 26 2 6 0x6943cc289 (.erase10 3 1 9 27 3 5 0x1b694247 (.triStar 9 0 (.erase10 3 1 10 23 0 6 0x68f5ca309 (.erase10 3 1 10 23 3 5 0x1a297509 (.triStar 10 2 (.erase10 3 1 12 27 3 6 0x6cf30a247 (.triStar 27 2 (.erase10 2 1 7 22 0 5 0x1858c1d7 (.triStar 7 2 (.erase10 2 1 7 25 3 5 0x19356207 (.triStar 7 0 (.triStar 13 2 (.erase10 3 0 6 21 2 4 0x595406 (.erase10 3 0 6 29 3 5 0x1d550184 (.triStar 29 2 (.failExc10 4 0 5 0x1948a243 (.failContra10 4 1 4 0x5cf1c6)))))))))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 1 (.triStar 5 1 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 2 2 (.triStar 5 2 (.failExc10 2 1 9 0x195da61124a204 (.erase10 2 0 6 18 3 10 0x5154d258e30b406 (.triStar 18 2 (.triStar 6 2 (.erase10 2 0 6 19 2 8 0x51559338c406 (.erase10 2 0 6 20 3 8 0x310395513486 (.triStar 6 1 (.triStar 20 1 (.erase10 2 0 6 22 3 4 0x593486 (.erase10 2 0 11 18 1 8 0x4d549038c2c6 (.erase10 2 0 11 18 3 6 0x55240c2c6 (.erase10 2 0 11 19 2 6 0x4d038c2c6 (.erase10 2 0 11 19 3 4 0x4d22c6 (.erase10 2 0 11 22 2 5 0x124162c6 (.erase10 2 0 11 22 3 4 0x5932c6 (.erase10 2 0 12 18 1 6 0x49640e30b (.erase10 2 0 12 19 3 7 0x144d038c2c6 (.erase10 2 0 12 20 3 6 0x39448c2c6 (.triStar 20 2 (.erase10 2 0 14 18 1 4 0x4d238c (.erase10 2 0 16 18 3 6 0x49038c2c6 (.failExc10 3 0 6 0x490346144 (.failContra10 3 1 9 0x91d769c3cc6d3)))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c25_g1_ok :
    ∃ ts, checkModelList modelsShard0_c25_g1 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 1 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 2 2 (.triStar 5 2 (.failExc10 2 1 9 0x195d869124a204 (.erase10 2 0 6 18 2 10 0x4d651254e30b190 (.erase10 2 0 6 19 3 10 0x5944954ce30b406 (.erase10 2 0 6 22 3 8 0x4d459038c2c6 (.erase10 2 0 11 18 3 10 0x4d651538c40b192 (.erase10 2 0 11 22 1 5 0xb193592 (.erase10 2 0 11 22 3 5 0xb193592 (.triStar 11 2 (.erase10 2 0 12 18 3 7 0x1349038b306 (.erase10 2 0 12 19 3 5 0x1348b306 (.erase10 2 0 16 19 2 5 0x1348b406 (.erase10 2 0 16 20 2 5 0x144ce40c (.failExc10 3 2 9 0x1751369138b202 (.erase10 3 1 7 22 0 7 0x1b5893cc287 (.erase10 3 1 7 22 2 6 0x58f24c287 (.erase10 3 1 7 24 2 8 0x6d85893ca307 (.erase10 3 1 7 24 3 6 0x3db616307 (.triStar 24 0 (.erase10 3 1 7 25 3 7 0x1b64a3181d6 (.triStar 7 2 (.erase10 3 1 7 27 0 5 0x1b318587 (.erase10 3 1 7 29 3 4 0x75b607 (.triStar 7 0 (.erase10 3 1 9 22 2 6 0x58f30a247 (.erase10 3 1 9 24 2 5 0x1858c247 (.erase10 3 1 9 27 2 5 0x166cf309 (.erase10 3 1 9 27 3 6 0x6d63ca247 (.triStar 27 0 (.erase10 3 1 9 29 3 5 0x1d318247 (.erase10 3 1 10 24 3 5 0x1b298247 (.erase10 3 1 10 25 3 5 0x19318287 (.erase10 3 1 12 25 3 4 0x65830a (.triStar 25 0 (.erase10 3 1 12 29 3 4 0x74f309 (.triStar 29 2 (.erase10 2 0 11 18 1 7 0x1448e40c2c6 (.triStar 11 2 (.failContra10 3 0 6 0x490346144)))))))))))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c25` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c25_ok :
    ∃ ts, checkModelList modelsShard0_c25 ts = true :=
  checkModelList_exists_append (certsShard0_c25_g0_ok) certsShard0_c25_g1_ok

private theorem certsShard0_c26_g0_ok :
    ∃ ts, checkModelList modelsShard0_c26_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 2 2 (.triStar 5 2 (.failExc10 2 1 8 0x44a21a6195c4 (.erase10 2 0 6 22 3 9 0x1551648e30b406 (.erase10 2 0 11 22 1 8 0x51648e30640b (.erase10 2 0 12 18 3 8 0x55448e2c640c (.erase10 2 0 12 21 3 9 0x1351548e2c640c (.erase10 2 0 12 22 2 9 0xe2c64d5512316 (.erase10 2 0 14 19 1 8 0x5544d230b40e (.erase10 2 0 14 20 1 8 0x4d448c2c640e (.erase10 2 0 14 21 2 5 0xc5544ce (.erase10 2 0 14 22 1 5 0x12314396 (.failExc10 3 2 7 0x1a5d42ce202 (.erase10 3 1 7 22 0 7 0x1b64928c1d6 (.erase10 3 1 7 22 2 6 0x58f289307 (.erase10 3 1 7 24 3 9 0xa3cc65b7581d6 (.erase10 3 1 7 25 3 9 0x1b61958f24c287 (.erase10 3 1 9 22 2 6 0x58f28c247 (.erase10 3 1 9 24 2 5 0x191d8256 (.erase10 3 1 9 27 0 8 0x61b64f287589 (.erase10 3 1 10 22 2 4 0x58c287 (.erase10 3 1 10 24 2 4 0x65858a (.erase10 3 1 10 27 0 5 0x1b6491ca (.erase10 3 1 10 29 0 7 0x1874c2473ca (.erase10 3 1 12 27 2 5 0x1b28958c (.erase10 3 1 12 27 3 5 0x1b28958c (.triStar 12 0 (.erase10 2 2 7 29 0 7 0x1b74f347143 (.erase10 3 1 9 29 2 6 0x74c28f247 (.erase10 3 1 9 29 3 5 0x163dd247 (.erase10 3 1 10 29 3 4 0x74a247 (.erase10 3 1 12 29 3 4 0x74c287 (.triStar 29 2 (.erase10 2 0 6 18 2 8 0x55448b38c190 (.erase10 2 0 11 18 1 6 0x48e40c2c6 (.erase10 2 0 11 18 3 6 0x48e40c2c6 (.erase10 2 0 14 22 3 5 0x1648e2c6 (.failExc10 4 0 5 0x13296383 (.failContra10 4 1 7 0x1d4903c7182))))))))))))))))))))))))))))))))))))))))))))),
    (.failExc10 4 0 9 0x174932ce25a283 (.failContra10 4 1 9 0x1b59c5071903c2)),
    (.triStar 2 1 (.triStar 3 1 (.triStar 2 2 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x1b69c40f284 (.erase10 2 1 7 23 2 10 0x61655920d2cc1d7 (.erase10 2 1 8 22 3 10 0x61565620d2cc1d7 (.erase10 2 1 8 23 0 8 0x5995cd2c81cc (.erase10 2 1 8 25 2 8 0x61654730b219 (.erase10 2 1 11 24 2 9 0x166195cd20c1cb (.erase10 2 1 12 21 2 8 0x5956482c75cc (.erase10 2 1 13 22 0 9 0x156565c834b1cc (.erase10 2 1 13 24 3 9 0x155985cb20734c (.failExc10 3 2 7 0x194dd44b245 (.erase10 3 0 7 21 3 5 0x1754c1c2 (.erase10 2 1 8 24 3 8 0x59854b34c207 (.triStar 24 0 (.failContra10 3 1 9 0x1269650638d288)))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 2 2 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x1a6c940f284 (.erase10 2 1 7 23 2 9 0x156565cd20b1cc (.erase10 2 1 8 21 0 9 0x195955cd2c81cc (.erase10 2 1 8 22 2 6 0x1d755620c (.failExc10 3 2 9 0x1d71364f2512c5 (.erase10 3 1 6 22 2 7 0x1649a20a18e (.erase10 3 1 6 22 3 8 0x51668d20e18a (.triStar 6 0 (.erase10 2 1 7 21 3 6 0x5d654c207 (.triStar 7 2 (.erase10 2 1 7 22 2 5 0x1654c207 (.erase10 2 1 11 21 2 5 0x162d5207 (.erase10 2 1 11 21 3 6 0x54d30b207 (.erase10 2 1 13 21 2 5 0x16355207 (.erase10 2 1 13 21 3 4 0x54d30b (.triStar 21 0 (.failContra10 3 1 8 0x51258a38d206)))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c26_g1_ok :
    ∃ ts, checkModelList modelsShard0_c26_g1 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 1 (.triStar 2 2 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 9 0x1d71a6cf250284 (.erase10 2 0 6 20 2 7 0x12511386143 (.erase10 2 1 7 22 3 8 0x20b1d85d5656 (.erase10 2 1 7 24 2 8 0x61564d20b1cc (.erase10 2 1 7 24 3 8 0x5d864d20c1cb (.triStar 7 0 (.erase10 2 1 7 25 2 7 0x1864d20c2c7 (.erase10 2 1 11 21 2 5 0x1854b1d9 (.erase10 2 1 12 24 2 5 0x151d960c (.erase10 2 1 13 21 3 7 0x1854b20d307 (.triStar 21 0 (.erase10 2 1 13 23 3 7 0x1754b20730d (.failExc10 3 2 7 0x194cf44b245 (.erase10 3 1 6 18 3 6 0x358494386 (.triStar 18 2 (.erase10 3 1 6 22 3 8 0x29b598386512 (.triStar 6 0 (.erase10 2 1 7 21 3 7 0x1654b348307 (.triStar 21 2 (.erase10 2 1 8 23 0 4 0x5d6207 (.erase10 2 1 8 23 3 6 0x5cd30b207 (.erase10 2 1 11 23 3 5 0x1754b207 (.triStar 11 2 (.failContra10 3 0 6 0x5d0307102)))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x1a70a2503c4 (.erase10 2 1 7 21 3 9 0xd2c7557599318 (.erase10 2 1 7 24 0 6 0x60d20c2c7 (.erase10 2 1 8 21 3 9 0x1755960d1cb20c (.erase10 2 1 8 22 3 9 0x1765660d1cb20c (.erase10 2 1 8 25 2 8 0x55664d2c7308 (.erase10 2 1 11 23 3 7 0x195d83481cb (.erase10 2 1 12 21 0 7 0x1754d2c81cc (.erase10 2 1 12 22 2 6 0x1cb5d654c (.erase10 2 1 12 23 2 6 0x5d52c81cc (.erase10 2 1 13 23 3 6 0x6171cd2cc (.failExc10 3 2 9 0x1a61b48f44b245 (.erase10 3 0 7 23 3 6 0x5d0307102 (.triStar 23 2 (.triStar 7 0 (.erase10 2 1 8 23 0 6 0x5cd2cc207 (.erase10 2 1 11 21 3 6 0x2c859754c (.triStar 11 2 (.erase10 2 1 13 22 3 5 0x859534c (.erase10 3 1 6 20 2 8 0x59454e28818d (.erase10 2 0 14 20 3 6 0x511386143 (.failContra10 3 1 8 0x59550a20e18d))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 9 0x1c75b68940f284 (.erase10 2 0 6 19 2 7 0x124d1386143 (.erase10 2 1 7 22 2 10 0x5596165cd2c81cc (.erase10 2 1 12 22 0 9 0x82c765855758c (.erase10 2 1 12 25 2 7 0x1865734b20c (.failExc10 3 2 7 0x1c50f2d1245 (.erase10 3 0 7 25 3 6 0x650307102 (.erase10 2 1 8 22 3 9 0x155995cd2c81cc (.failContra10 3 1 10 0x34828659549d4ce))))))))))))))))),
    (.triStar 2 1 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x1b74a2503c4 (.erase10 2 0 6 20 2 7 0x13511386143 (.erase10 2 1 7 21 0 6 0x54d20c2c7 (.erase10 2 1 7 24 3 7 0x1961534b1cc (.erase10 2 1 8 24 3 7 0x1960d2c720c (.erase10 2 1 13 24 0 7 0x185481cd2cc (.failExc10 3 1 7 0x1850d28818e (.failContra10 3 2 7 0x1548f44b245))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c26` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c26_ok :
    ∃ ts, checkModelList modelsShard0_c26 ts = true :=
  checkModelList_exists_append (certsShard0_c26_g0_ok) certsShard0_c26_g1_ok

end ClassicalSchur.TriangleRamseyFour62
