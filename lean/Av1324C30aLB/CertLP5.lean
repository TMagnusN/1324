-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false
set_option maxRecDepth 4096

private noncomputable def rows115to116 : List (List LPEntry) :=
  [
    [
      ⟨1254761, false, [(0, 93658094), (1, 756409351)], 1⟩,
      ⟨1823705, false, [(1, 333463946), (2, 615348280)], 1⟩,
      ⟨2547654, false, [(2, 526324331), (3, 466029707)], 1⟩,
      ⟨3645255, false, [(3, 615188695), (4, 407725452)], 1⟩,
      ⟨5167617, false, [(4, 867243235), (5, 224898553)], 1⟩,
      ⟨7490972, false, [(5, 1074221562), (6, 68078907)], 1⟩,
      ⟨13109591, false, [(6, 1169153187), (7, 10613857)], 1⟩, ⟨30231223, true, [], 0⟩
    ]
  ]

private theorem valid115to116 : ValidRows 115 116 :=
  ValidRows.of_chunk rows115to116 rfl (by decide +kernel)

private noncomputable def rows116to117 : List (List LPEntry) :=
  [
    [
      ⟨1198684, false, [(0, 93656698), (1, 756409351)], 1⟩,
      ⟨1742255, false, [(1, 333461096), (2, 615349356)], 1⟩,
      ⟨2433967, false, [(2, 526320285), (3, 466031659)], 1⟩,
      ⟨3482757, false, [(3, 615182895), (4, 407728768)], 1⟩,
      ⟨4937518, false, [(4, 867237816), (5, 224901673)], 1⟩,
      ⟨7158062, false, [(5, 1074218191), (6, 68080467)], 1⟩,
      ⟨12529771, false, [(6, 1169151851), (7, 10614341)], 1⟩, ⟨28918140, true, [], 0⟩
    ]
  ]

private theorem valid116to117 : ValidRows 116 117 :=
  ValidRows.of_chunk rows116to117 rfl (by decide +kernel)

private noncomputable def rows117to118 : List (List LPEntry) :=
  [
    [
      ⟨1145145, false, [(0, 93655366), (1, 756409351)], 1⟩,
      ⟨1664489, false, [(1, 333458376), (2, 615350384)], 1⟩,
      ⟨2325414, false, [(2, 526316422), (3, 466033523)], 1⟩,
      ⟨3327586, false, [(3, 615177357), (4, 407731933)], 1⟩,
      ⟨4717777, false, [(4, 867232640), (5, 224904652)], 1⟩,
      ⟨6840096, false, [(5, 1074214972), (6, 68081957)], 1⟩,
      ⟨11975798, false, [(6, 1169150574), (7, 10614802)], 1⟩, ⟨27662091, true, [], 0⟩
    ]
  ]

private theorem valid117to118 : ValidRows 117 118 :=
  ValidRows.of_chunk rows117to118 rfl (by decide +kernel)

private noncomputable def rows118to119 : List (List LPEntry) :=
  [
    [
      ⟨1094028, false, [(0, 93654093), (1, 756409351)], 1⟩,
      ⟨1590236, false, [(1, 333455778), (2, 615351365)], 1⟩,
      ⟨2221759, false, [(2, 526312732), (3, 466035303)], 1⟩,
      ⟨3179407, false, [(3, 615172069), (4, 407734957)], 1⟩,
      ⟨4507921, false, [(4, 867227697), (5, 224907497)], 1⟩,
      ⟨6536394, false, [(5, 1074211897), (6, 68083381)], 1⟩,
      ⟨11446507, false, [(6, 1169149354), (7, 10615243)], 1⟩, ⟨26460598, true, [], 0⟩
    ]
  ]

private theorem valid118to119 : ValidRows 118 119 :=
  ValidRows.of_chunk rows118to119 rfl (by decide +kernel)

private noncomputable def rows119to120 : List (List LPEntry) :=
  [
    [
      ⟨1045220, false, [(0, 93652879), (1, 756409351)], 1⟩,
      ⟨1519335, false, [(1, 333453298), (2, 615352301)], 1⟩,
      ⟨2122778, false, [(2, 526309210), (3, 466037003)], 1⟩,
      ⟨3037899, false, [(3, 615167018), (4, 407737844)], 1⟩,
      ⟨4307498, false, [(4, 867222977), (5, 224910215)], 1⟩,
      ⟨6246306, false, [(5, 1074208960), (6, 68084740)], 1⟩,
      ⟨10940787, false, [(6, 1169148188), (7, 10615664)], 1⟩, ⟨25311291, true, [], 0⟩
    ]
  ]

private theorem valid119to120 : ValidRows 119 120 :=
  ValidRows.of_chunk rows119to120 rfl (by decide +kernel)

private noncomputable def rows120to121 : List (List LPEntry) :=
  [
    [
      ⟨998616, false, [(0, 93651719), (1, 756409351)], 1⟩,
      ⟨1451632, false, [(1, 333450930), (2, 615353196)], 1⟩,
      ⟨2028256, false, [(2, 526305846), (3, 466038626)], 1⟩,
      ⟨2902757, false, [(3, 615162195), (4, 407740601)], 1⟩,
      ⟨4116077, false, [(4, 867218468), (5, 224912810)], 1⟩,
      ⟨5969215, false, [(5, 1074206154), (6, 68086039)], 1⟩,
      ⟨10457577, false, [(6, 1169147075), (7, 10616067)], 1⟩, ⟨24211904, true, [], 0⟩
    ]
  ]

private theorem valid120to121 : ValidRows 120 121 :=
  ValidRows.of_chunk rows120to121 rfl (by decide +kernel)

private noncomputable def rows121to122 : List (List LPEntry) :=
  [
    [
      ⟨954114, false, [(0, 93650611), (1, 756409351)], 1⟩,
      ⟨1386980, false, [(1, 333448668), (2, 615354050)], 1⟩,
      ⟨1937990, false, [(2, 526302633), (3, 466040176)], 1⟩,
      ⟨2773691, false, [(3, 615157589), (4, 407743234)], 1⟩,
      ⟨3933249, false, [(4, 867214162), (5, 224915289)], 1⟩,
      ⟨5704530, false, [(5, 1074203474), (6, 68087279)], 1⟩,
      ⟨9995865, false, [(6, 1169146011), (7, 10616452)], 1⟩, ⟨23160269, true, [], 0⟩
    ]
  ]

private theorem valid121to122 : ValidRows 121 122 :=
  ValidRows.of_chunk rows121to122 rfl (by decide +kernel)

private noncomputable def rows122to123 : List (List LPEntry) :=
  [
    [
      ⟨911618, false, [(0, 93649554), (1, 756409351)], 1⟩,
      ⟨1325240, false, [(1, 333446508), (2, 615354866)], 1⟩,
      ⟨1851784, false, [(2, 526299565), (3, 466041656)], 1⟩,
      ⟨2650423, false, [(3, 615153189), (4, 407745749)], 1⟩,
      ⟨3758622, false, [(4, 867210049), (5, 224917656)], 1⟩,
      ⟨5451688, false, [(5, 1074200914), (6, 68088464)], 1⟩,
      ⟨9554684, false, [(6, 1169144994), (7, 10616819)], 1⟩, ⟨22154311, true, [], 0⟩
    ]
  ]

private theorem valid122to123 : ValidRows 122 123 :=
  ValidRows.of_chunk rows122to123 rfl (by decide +kernel)

private noncomputable def rows123to124 : List (List LPEntry) :=
  [
    [
      ⟨871036, false, [(0, 93648544), (1, 756409351)], 1⟩,
      ⟨1266278, false, [(1, 333444445), (2, 615355645)], 1⟩,
      ⟨1769454, false, [(2, 526296635), (3, 466043070)], 1⟩,
      ⟨2532688, false, [(3, 615148987), (4, 407748151)], 1⟩,
      ⟨3591823, false, [(4, 867206121), (5, 224919918)], 1⟩,
      ⟨5210153, false, [(5, 1074198468), (6, 68089596)], 1⟩,
      ⟨9133113, false, [(6, 1169144022), (7, 10617170)], 1⟩, ⟨21192046, true, [], 0⟩
    ]
  ]

private theorem valid123to124 : ValidRows 123 124 :=
  ValidRows.of_chunk rows123to124 rfl (by decide +kernel)

private noncomputable def rows124to125 : List (List LPEntry) :=
  [
    [
      ⟨832280, false, [(0, 93647579), (1, 756409351)], 1⟩,
      ⟨1209967, false, [(1, 333442475), (2, 615356389)], 1⟩,
      ⟨1690821, false, [(2, 526293836), (3, 466044420)], 1⟩,
      ⟨2420235, false, [(3, 615144974), (4, 407750446)], 1⟩,
      ⟨3432497, false, [(4, 867202368), (5, 224922078)], 1⟩,
      ⟨4979413, false, [(5, 1074196132), (6, 68090677)], 1⟩,
      ⟨8730271, false, [(6, 1169143094), (7, 10617506)], 1⟩, ⟨20271577, true, [], 0⟩
    ]
  ]

private theorem valid124to125 : ValidRows 124 125 :=
  ValidRows.of_chunk rows124to125 rfl (by decide +kernel)

private noncomputable def rows125to126 : List (List LPEntry) :=
  [
    [
      ⟨795267, false, [(0, 93646658), (1, 756409351)], 1⟩,
      ⟨1156187, false, [(1, 333440594), (2, 615357099)], 1⟩,
      ⟨1615718, false, [(2, 526291163), (3, 466045710)], 1⟩,
      ⟨2312824, false, [(3, 615141140), (4, 407752637)], 1⟩,
      ⟨3280304, false, [(4, 867198784), (5, 224924142)], 1⟩,
      ⟨4758979, false, [(5, 1074193900), (6, 68091710)], 1⟩,
      ⟨8345318, false, [(6, 1169142207), (7, 10617827)], 1⟩, ⟨19391088, true, [], 0⟩
    ]
  ]

private theorem valid125to126 : ValidRows 125 126 :=
  ValidRows.of_chunk rows125to126 rfl (by decide +kernel)

private noncomputable def rows126to127 : List (List LPEntry) :=
  [
    [
      ⟨759917, false, [(0, 93645779), (1, 756409351)], 1⟩,
      ⟨1104821, false, [(1, 333438797), (2, 615357778)], 1⟩,
      ⟨1543985, false, [(2, 526288610), (3, 466046942)], 1⟩,
      ⟨2210226, false, [(3, 615137478), (4, 407754730)], 1⟩,
      ⟨3134920, false, [(4, 867195359), (5, 224926113)], 1⟩,
      ⟨4548386, false, [(5, 1074191767), (6, 68092697)], 1⟩,
      ⟨7977452, false, [(6, 1169141359), (7, 10618133)], 1⟩, ⟨18548843, true, [], 0⟩
    ]
  ]

private theorem valid126to127 : ValidRows 126 127 :=
  ValidRows.of_chunk rows126to127 rfl (by decide +kernel)

private noncomputable def rows127to128 : List (List LPEntry) :=
  [
    [
      ⟨726155, false, [(0, 93644938), (1, 756409351)], 1⟩,
      ⟨1055761, false, [(1, 333437081), (2, 615358426)], 1⟩,
      ⟨1475467, false, [(2, 526286172), (3, 466048119)], 1⟩,
      ⟨2112222, false, [(3, 615133981), (4, 407756730)], 1⟩,
      ⟨2996038, false, [(4, 867192088), (5, 224927996)], 1⟩,
      ⟨4347189, false, [(5, 1074189730), (6, 68093640)], 1⟩,
      ⟨7625908, false, [(6, 1169140549), (7, 10618426)], 1⟩, ⟨17743181, true, [], 0⟩
    ]
  ]

private theorem valid127to128 : ValidRows 127 128 :=
  ValidRows.of_chunk rows127to128 rfl (by decide +kernel)

private noncomputable def rows128to129 : List (List LPEntry) :=
  [
    [
      ⟨693908, false, [(0, 93644136), (1, 756409351)], 1⟩,
      ⟨1008900, false, [(1, 333435441), (2, 615359045)], 1⟩,
      ⟨1410019, false, [(2, 526283843), (3, 466049242)], 1⟩,
      ⟨2018603, false, [(3, 615130639), (4, 407758640)], 1⟩,
      ⟨2863362, false, [(4, 867188963), (5, 224929795)], 1⟩,
      ⟨4154964, false, [(5, 1074187784), (6, 68094541)], 1⟩,
      ⟨7289955, false, [(6, 1169139774), (7, 10618706)], 1⟩, ⟨16972512, true, [], 0⟩
    ]
  ]

private theorem valid128to129 : ValidRows 128 129 :=
  ValidRows.of_chunk rows128to129 rfl (by decide +kernel)

private noncomputable def rows129to130 : List (List LPEntry) :=
  [
    [
      ⟨663107, false, [(0, 93643369), (1, 756409351)], 1⟩,
      ⟨964140, false, [(1, 333433875), (2, 615359637)], 1⟩,
      ⟨1347502, false, [(2, 526281618), (3, 466050316)], 1⟩,
      ⟨1929171, false, [(3, 615127447), (4, 407760465)], 1⟩,
      ⟨2736612, false, [(4, 867185978), (5, 224931513)], 1⟩,
      ⟨3971306, false, [(5, 1074185924), (6, 68095401)], 1⟩,
      ⟨6968895, false, [(6, 1169139034), (7, 10618973)], 1⟩, ⟨16235317, true, [], 0⟩
    ]
  ]

private theorem valid129to130 : ValidRows 129 130 :=
  ValidRows.of_chunk rows129to130 rfl (by decide +kernel)

private noncomputable def rows130to131 : List (List LPEntry) :=
  [
    [
      ⟨633687, false, [(0, 93642637), (1, 756409351)], 1⟩,
      ⟨921384, false, [(1, 333432380), (2, 615360202)], 1⟩,
      ⟨1287782, false, [(2, 526279492), (3, 466051342)], 1⟩,
      ⟨1843736, false, [(3, 615124398), (4, 407762208)], 1⟩,
      ⟨2615520, false, [(4, 867183126), (5, 224933155)], 1⟩,
      ⟨3795829, false, [(5, 1074184147), (6, 68096224)], 1⟩,
      ⟨6662062, false, [(6, 1169138327), (7, 10619229)], 1⟩, ⟨15530142, true, [], 0⟩
    ]
  ]

private theorem valid130to131 : ValidRows 130 131 :=
  ValidRows.of_chunk rows130to131 rfl (by decide +kernel)

private noncomputable def rows131to132 : List (List LPEntry) :=
  [
    [
      ⟨605586, false, [(0, 93647407), (1, 756404705), (7, 144)], 1⟩,
      ⟨880542, false, [(1, 333430951), (2, 615360741)], 1⟩,
      ⟨1230732, false, [(2, 526277462), (3, 466052321)], 1⟩,
      ⟨1762117, false, [(3, 615121485), (4, 407763873)], 1⟩,
      ⟨2499831, false, [(4, 867180401), (5, 224934723)], 1⟩,
      ⟨3628165, false, [(5, 1074182450), (6, 68097009)], 1⟩,
      ⟨6368821, false, [(6, 1169137651), (7, 10619473)], 1⟩, ⟨14855596, true, [], 0⟩
    ]
  ]

private theorem valid131to132 : ValidRows 131 132 :=
  ValidRows.of_chunk rows131to132 rfl (by decide +kernel)

private noncomputable def rows132to133 : List (List LPEntry) :=
  [
    [
      ⟨578741, false, [(0, 93646739), (1, 756404705), (7, 144)], 1⟩,
      ⟨841527, false, [(1, 333429586), (2, 615361257)], 1⟩,
      ⟨1176232, false, [(2, 526275522), (3, 466053257)], 1⟩,
      ⟨1684142, false, [(3, 615118702), (4, 407765464)], 1⟩,
      ⟨2389300, false, [(4, 867177798), (5, 224936222)], 1⟩,
      ⟨3467962, false, [(5, 1074180828), (6, 68097760)], 1⟩,
      ⟨6088564, false, [(6, 1169137005), (7, 10619707)], 1⟩, ⟨14210349, true, [], 0⟩
    ]
  ]

private theorem valid132to133 : ValidRows 132 133 :=
  ValidRows.of_chunk rows132to133 rfl (by decide +kernel)

private noncomputable def rows133to134 : List (List LPEntry) :=
  [
    [
      ⟨553098, false, [(0, 93646101), (1, 756404705), (7, 144)], 1⟩,
      ⟨804256, false, [(1, 333428282), (2, 615361749)], 1⟩,
      ⟨1124166, false, [(2, 526273669), (3, 466054151)], 1⟩,
      ⟨1609646, false, [(3, 615116044), (4, 407766984)], 1⟩,
      ⟨2283695, false, [(4, 867175311), (5, 224937654)], 1⟩,
      ⟨3314885, false, [(5, 1074179278), (6, 68098477)], 1⟩,
      ⟨5820711, false, [(6, 1169136388), (7, 10619930)], 1⟩, ⟨13593128, true, [], 0⟩
    ]
  ]

private theorem valid133to134 : ValidRows 133 134 :=
  ValidRows.of_chunk rows133to134 rfl (by decide +kernel)

private noncomputable def rows134to135 : List (List LPEntry) :=
  [
    [
      ⟨528600, false, [(0, 93645491), (1, 756404705), (7, 144)], 1⟩,
      ⟨768650, false, [(1, 333427037), (2, 615362220)], 1⟩,
      ⟨1074424, false, [(2, 526271899), (3, 466055005)], 1⟩,
      ⟨1538472, false, [(3, 615113503), (4, 407768436)], 1⟩,
      ⟨2182794, false, [(4, 867172934), (5, 224939022)], 1⟩,
      ⟨3168614, false, [(5, 1074177797), (6, 68099163)], 1⟩,
      ⟨5564709, false, [(6, 1169135798), (7, 10620143)], 1⟩, ⟨13002716, true, [], 0⟩
    ]
  ]

private theorem valid134to135 : ValidRows 134 135 :=
  ValidRows.of_chunk rows134to135 rfl (by decide +kernel)

theorem cert_lp_shard5_rows : ValidRows 115 135 :=
  (ValidRows.join (ValidRows.join (ValidRows.join (ValidRows.join valid115to116 valid116to117) (ValidRows.join valid117to118 (ValidRows.join valid118to119 valid119to120))) (ValidRows.join (ValidRows.join valid120to121 valid121to122) (ValidRows.join valid122to123 (ValidRows.join valid123to124 valid124to125)))) (ValidRows.join (ValidRows.join (ValidRows.join valid125to126 valid126to127) (ValidRows.join valid127to128 (ValidRows.join valid128to129 valid129to130))) (ValidRows.join (ValidRows.join valid130to131 valid131to132) (ValidRows.join valid132to133 (ValidRows.join valid133to134 valid134to135)))))

end Av1324C30aLB
