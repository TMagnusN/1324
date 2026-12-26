-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false
set_option maxRecDepth 4096

private noncomputable def rows94to95 : List (List LPEntry) :=
  [
    [
      ⟨3438024, false, [(0, 90442986), (1, 759954802)], 1⟩,
      ⟨4989279, false, [(1, 156598966), (2, 742845372)], 1⟩,
      ⟨6963394, false, [(2, 525758285), (3, 467267890)], 1⟩,
      ⟨9950048, false, [(3, 614933942), (4, 408758619)], 1⟩,
      ⟨14084741, false, [(4, 867625903), (5, 225470740)], 1⟩,
      ⟨20367167, false, [(5, 1075143310), (6, 68244232)], 1⟩,
      ⟨35429424, false, [(6, 1170309805), (7, 10635204)], 1⟩, ⟨79947459, true, [], 0⟩
    ]
  ]

private theorem valid94to95 : DualRows 94 95 :=
  DualRows.of_chunk rows94to95 rfl (by decide +kernel)

private noncomputable def rows95to96 : List (List LPEntry) :=
  [
    [
      ⟨3283051, false, [(0, 90439118), (1, 759954802)], 1⟩,
      ⟨4764672, false, [(1, 156590239), (2, 742848951)], 1⟩,
      ⟨6650327, false, [(2, 525747108), (3, 467273282)], 1⟩,
      ⟨9503572, false, [(3, 614917954), (4, 408767758)], 1⟩,
      ⟨13454051, false, [(4, 867610994), (5, 225479322)], 1⟩,
      ⟨19458264, false, [(5, 1075134070), (6, 68248508)], 1⟩,
      ⟨33861190, false, [(6, 1170306175), (7, 10636517)], 1⟩, ⟨76505842, true, [], 0⟩
    ]
  ]

private theorem valid95to96 : DualRows 95 96 :=
  DualRows.of_chunk rows95to96 rfl (by decide +kernel)

private noncomputable def rows96to97 : List (List LPEntry) :=
  [
    [
      ⟨3135231, false, [(0, 90435428), (1, 759954802)], 1⟩,
      ⟨4550407, false, [(1, 156581914), (2, 742852366)], 1⟩,
      ⟨6351642, false, [(2, 525736444), (3, 467278426)], 1⟩,
      ⟨9077540, false, [(3, 614902698), (4, 408776477)], 1⟩,
      ⟨12852137, false, [(4, 867596766), (5, 225487511)], 1⟩,
      ⟨18590596, false, [(5, 1075125250), (6, 68252589)], 1⟩,
      ⟨32363181, false, [(6, 1170302708), (7, 10637770)], 1⟩, ⟨73212381, true, [], 0⟩
    ]
  ]

private theorem valid96to97 : DualRows 96 97 :=
  DualRows.of_chunk rows96to97 rfl (by decide +kernel)

private noncomputable def rows97to98 : List (List LPEntry) :=
  [
    [
      ⟨2994220, false, [(0, 90431908), (1, 759954802)], 1⟩,
      ⟨4345990, false, [(1, 156573972), (2, 742855624)], 1⟩,
      ⟨6066655, false, [(2, 525726269), (3, 467283333)], 1⟩,
      ⟨8670983, false, [(3, 614888139), (4, 408784799)], 1⟩,
      ⟨12277645, false, [(4, 867583185), (5, 225495328)], 1⟩,
      ⟨17762245, false, [(5, 1075116830), (6, 68256486)], 1⟩,
      ⟨30932204, false, [(6, 1170299395), (7, 10638967)], 1⟩, ⟨70060699, true, [], 0⟩
    ]
  ]

private theorem valid97to98 : DualRows 97 98 :=
  DualRows.of_chunk rows97to98 rfl (by decide +kernel)

private noncomputable def rows98to99 : List (List LPEntry) :=
  [
    [
      ⟨2859691, false, [(0, 90428550), (1, 759954802)], 1⟩,
      ⟨4150951, false, [(1, 156566394), (2, 742858733)], 1⟩,
      ⟨5794716, false, [(2, 525716560), (3, 467288017)], 1⟩,
      ⟨8282982, false, [(3, 614874245), (4, 408792740)], 1⟩,
      ⟨11729291, false, [(4, 867570223), (5, 225502789)], 1⟩,
      ⟨16971385, false, [(5, 1075108791), (6, 68260207)], 1⟩,
      ⟨29565214, false, [(6, 1170296231), (7, 10640111)], 1⟩, ⟨67044692, true, [], 0⟩
    ]
  ]

private theorem valid98to99 : DualRows 98 99 :=
  DualRows.of_chunk rows98to99 rfl (by decide +kernel)

private noncomputable def rows99to100 : List (List LPEntry) :=
  [
    [
      ⟨2731336, false, [(0, 90425346), (1, 759954802)], 1⟩,
      ⟨3964845, false, [(1, 156559163), (2, 742861699)], 1⟩,
      ⟨5535207, false, [(2, 525707294), (3, 467292486)], 1⟩,
      ⟨7912665, false, [(3, 614860984), (4, 408800319)], 1⟩,
      ⟨11205851, false, [(4, 867557850), (5, 225509911)], 1⟩,
      ⟨16216278, false, [(5, 1075101115), (6, 68263759)], 1⟩,
      ⟨28259306, false, [(6, 1170293208), (7, 10641204)], 1⟩, ⟨64158520, true, [], 0⟩
    ]
  ]

private theorem valid99to100 : DualRows 99 100 :=
  DualRows.of_chunk rows99to100 rfl (by decide +kernel)

private noncomputable def rows100to101 : List (List LPEntry) :=
  [
    [
      ⟨2608861, false, [(0, 90422289), (1, 759954802)], 1⟩,
      ⟨3787249, false, [(1, 156552263), (2, 742864529)], 1⟩,
      ⟨5287542, false, [(2, 525698452), (3, 467296751)], 1⟩,
      ⟨7559202, false, [(3, 614848327), (4, 408807554)], 1⟩,
      ⟨10706163, false, [(4, 867546038), (5, 225516710)], 1⟩,
      ⟨15495271, false, [(5, 1075093785), (6, 68267151)], 1⟩,
      ⟨27011709, false, [(6, 1170290320), (7, 10642248)], 1⟩, ⟨61396593, true, [], 0⟩
    ]
  ]

private theorem valid100to101 : DualRows 100 101 :=
  DualRows.of_chunk rows100to101 rfl (by decide +kernel)

private noncomputable def rows101to102 : List (List LPEntry) :=
  [
    [
      ⟨2491988, false, [(0, 90419371), (1, 759954802)], 1⟩,
      ⟨3617761, false, [(1, 156545678), (2, 742867231)], 1⟩,
      ⟨5051164, false, [(2, 525690012), (3, 467300822)], 1⟩,
      ⟨7221804, false, [(3, 614836245), (4, 408814460)], 1⟩,
      ⟨10229121, false, [(4, 867534761), (5, 225523201)], 1⟩,
      ⟨14806789, false, [(5, 1075086787), (6, 68270390)], 1⟩,
      ⟨25819782, false, [(6, 1170287560), (7, 10643245)], 1⟩, ⟨58753563, true, [], 0⟩
    ]
  ]

private theorem valid101to102 : DualRows 101 102 :=
  DualRows.of_chunk rows101to102 rfl (by decide +kernel)

private noncomputable def rows102to103 : List (List LPEntry) :=
  [
    [
      ⟨2380452, false, [(0, 90416587), (1, 759954802)], 1⟩,
      ⟨3456000, false, [(1, 156539393), (2, 742869809)], 1⟩,
      ⟨4825543, false, [(2, 525681957), (3, 467304707)], 1⟩,
      ⟨6899720, false, [(3, 614824711), (4, 408821052)], 1⟩,
      ⟨9773673, false, [(4, 867523995), (5, 225529398)], 1⟩,
      ⟨14149333, false, [(5, 1075080104), (6, 68273483)], 1⟩,
      ⟨24681005, false, [(6, 1170284924), (7, 10644198)], 1⟩, ⟨56224311, true, [], 0⟩
    ]
  ]

private theorem valid102to103 : DualRows 102 103 :=
  DualRows.of_chunk rows102to103 rfl (by decide +kernel)

private noncomputable def rows103to104 : List (List LPEntry) :=
  [
    [
      ⟨2274002, false, [(0, 90413930), (1, 759954802)], 1⟩,
      ⟨3301603, false, [(1, 156533394), (2, 742872270)], 1⟩,
      ⟨4610176, false, [(2, 525674267), (3, 467308416)], 1⟩,
      ⟨6592238, false, [(3, 614813700), (4, 408827345)], 1⟩,
      ⟨9338817, false, [(4, 867513715), (5, 225535315)], 1⟩,
      ⟨13521476, false, [(5, 1075073721), (6, 68276436)], 1⟩,
      ⟨23592974, false, [(6, 1170282406), (7, 10645108)], 1⟩, ⟨53803940, true, [], 0⟩
    ]
  ]

private theorem valid103to104 : DualRows 103 104 :=
  DualRows.of_chunk rows103to104 rfl (by decide +kernel)

private noncomputable def rows104to105 : List (List LPEntry) :=
  [
    [
      ⟨2172399, false, [(0, 90411394), (1, 759954802)], 1⟩,
      ⟨3154225, false, [(1, 156527668), (2, 742874618)], 1⟩,
      ⟨4404584, false, [(2, 525666927), (3, 467311957)], 1⟩,
      ⟨6298678, false, [(3, 614803188), (4, 408833354)], 1⟩,
      ⟨8923601, false, [(4, 867503900), (5, 225540964)], 1⟩,
      ⟨12921858, false, [(5, 1075067626), (6, 68279257)], 1⟩,
      ⟨22553395, false, [(6, 1170279999), (7, 10645978)], 1⟩, ⟨51487762, true, [], 0⟩
    ]
  ]

private theorem valid104to105 : DualRows 104 105 :=
  DualRows.of_chunk rows104to105 rfl (by decide +kernel)

private noncomputable def rows105to106 : List (List LPEntry) :=
  [
    [
      ⟨2075416, false, [(0, 90408973), (1, 759954802)], 1⟩,
      ⟨3013539, false, [(1, 156522202), (2, 742876861)], 1⟩,
      ⟨4208311, false, [(2, 525659919), (3, 467315337)], 1⟩,
      ⟨6018395, false, [(3, 614793151), (4, 408839090)], 1⟩,
      ⟨8527118, false, [(4, 867494528), (5, 225546359)], 1⟩,
      ⟨12349183, false, [(5, 1075061805), (6, 68281951)], 1⟩,
      ⟨21560081, false, [(6, 1170277700), (7, 10646809)], 1⟩, ⟨49271292, true, [], 0⟩
    ]
  ]

private theorem valid105to106 : DualRows 105 106 :=
  DualRows.of_chunk rows105to106 rfl (by decide +kernel)

private noncomputable def rows106to107 : List (List LPEntry) :=
  [
    [
      ⟨1982838, false, [(0, 90406662), (1, 759954802)], 1⟩,
      ⟨2879231, false, [(1, 156516984), (2, 742879001)], 1⟩,
      ⟨4020924, false, [(2, 525653229), (3, 467318564)], 1⟩,
      ⟨5750774, false, [(3, 614783568), (4, 408844568)], 1⟩,
      ⟨8148503, false, [(4, 867485578), (5, 225551511)], 1⟩,
      ⟨11802218, false, [(5, 1075056245), (6, 68284524)], 1⟩,
      ⟨20610946, false, [(6, 1170275503), (7, 10647604)], 1⟩, ⟨47150238, true, [], 0⟩
    ]
  ]

private theorem valid106to107 : DualRows 106 107 :=
  DualRows.of_chunk rows106to107 rfl (by decide +kernel)

private noncomputable def rows107to108 : List (List LPEntry) :=
  [
    [
      ⟨1894457, false, [(0, 90404456), (1, 759954802)], 1⟩,
      ⟨2751005, false, [(1, 156512002), (2, 742881045)], 1⟩,
      ⟨3842012, false, [(2, 525646841), (3, 467321645)], 1⟩,
      ⟨5495230, false, [(3, 614774417), (4, 408849798)], 1⟩,
      ⟨7786935, false, [(4, 867477031), (5, 225556430)], 1⟩,
      ⟨11279786, false, [(5, 1075050934), (6, 68286982)], 1⟩,
      ⟨19703998, false, [(6, 1170273403), (7, 10648363)], 1⟩, ⟨45120492, true, [], 0⟩
    ]
  ]

private theorem valid107to108 : DualRows 107 108 :=
  DualRows.of_chunk rows107to108 rfl (by decide +kernel)

private noncomputable def rows108to109 : List (List LPEntry) :=
  [
    [
      ⟨1810080, false, [(0, 90402350), (1, 759954802)], 1⟩,
      ⟨2628580, false, [(1, 156507245), (2, 742882996)], 1⟩,
      ⟨3671182, false, [(2, 525640742), (3, 467324587)], 1⟩,
      ⟨5251205, false, [(3, 614765679), (4, 408854793)], 1⟩,
      ⟨7441630, false, [(4, 867468868), (5, 225561128)], 1⟩,
      ⟨10780767, false, [(5, 1075045861), (6, 68289330)], 1⟩,
      ⟨18837337, false, [(6, 1170271397), (7, 10649088)], 1⟩, ⟨43178123, true, [], 0⟩
    ]
  ]

private theorem valid108to109 : DualRows 108 109 :=
  DualRows.of_chunk rows108to109 rfl (by decide +kernel)

private noncomputable def rows109to110 : List (List LPEntry) :=
  [
    [
      ⟨1729520, false, [(0, 90400339), (1, 759954802)], 1⟩,
      ⟨2511673, false, [(1, 332232123), (2, 617057312)], 1⟩,
      ⟨3508059, false, [(2, 525634918), (3, 467327396)], 1⟩,
      ⟨5018170, false, [(3, 614757334), (4, 408859562)], 1⟩,
      ⟨7111842, false, [(4, 867461073), (5, 225565616)], 1⟩,
      ⟨10304093, false, [(5, 1075041016), (6, 68291572)], 1⟩,
      ⟨18009150, false, [(6, 1170269480), (7, 10649781)], 1⟩, ⟨41319370, true, [], 0⟩
    ]
  ]

private theorem valid109to110 : DualRows 109 110 :=
  DualRows.of_chunk rows109to110 rfl (by decide +kernel)

private noncomputable def rows110to111 : List (List LPEntry) :=
  [
    [
      ⟨1652593, false, [(0, 90398418), (1, 759954802)], 1⟩,
      ⟨2400038, false, [(1, 332228207), (2, 617058790)], 1⟩,
      ⟨3352290, false, [(2, 525629357), (3, 467330078)], 1⟩,
      ⟨4795618, false, [(3, 614749364), (4, 408864117)], 1⟩,
      ⟨6796860, false, [(4, 867453627), (5, 225569901)], 1⟩,
      ⟨9848746, false, [(5, 1075036387), (6, 68293714)], 1⟩,
      ⟨17217708, false, [(6, 1170267648), (7, 10650443)], 1⟩, ⟨39540634, true, [], 0⟩
    ]
  ]

private theorem valid110to111 : DualRows 110 111 :=
  DualRows.of_chunk rows110to111 rfl (by decide +kernel)

private noncomputable def rows111to112 : List (List LPEntry) :=
  [
    [
      ⟨1579135, false, [(0, 90396585), (1, 759954802)], 1⟩,
      ⟨2293437, false, [(1, 332224467), (2, 617060201)], 1⟩,
      ⟨3203535, false, [(2, 525624046), (3, 467332640)], 1⟩,
      ⟨4583070, false, [(3, 614741753), (4, 408868468)], 1⟩,
      ⟨6496006, false, [(4, 867446515), (5, 225573995)], 1⟩,
      ⟨9413755, false, [(5, 1075031965), (6, 68295760)], 1⟩,
      ⟨16461360, false, [(6, 1170265897), (7, 10651076)], 1⟩, ⟨37838470, true, [], 0⟩
    ]
  ]

private theorem valid111to112 : DualRows 111 112 :=
  DualRows.of_chunk rows111to112 rfl (by decide +kernel)

private noncomputable def rows112to113 : List (List LPEntry) :=
  [
    [
      ⟨1508990, false, [(0, 90394834), (1, 759954802)], 1⟩,
      ⟨2191638, false, [(1, 332220896), (2, 617061549)], 1⟩,
      ⟨3061472, false, [(2, 525618973), (3, 467335087)], 1⟩,
      ⟨4380065, false, [(3, 614734483), (4, 408872623)], 1⟩,
      ⟨6208635, false, [(4, 867439722), (5, 225577905)], 1⟩,
      ⟨8998195, false, [(5, 1075027741), (6, 68297715)], 1⟩,
      ⟨15738530, false, [(6, 1170264224), (7, 10651681)], 1⟩, ⟨36209581, true, [], 0⟩
    ]
  ]

private theorem valid112to113 : DualRows 112 113 :=
  DualRows.of_chunk rows112to113 rfl (by decide +kernel)

private noncomputable def rows113to114 : List (List LPEntry) :=
  [
    [
      ⟨1442005, false, [(0, 90393162), (1, 759954802)], 1⟩,
      ⟨2094421, false, [(1, 332217485), (2, 617062836)], 1⟩,
      ⟨2925793, false, [(2, 525614129), (3, 467337423)], 1⟩,
      ⟨4186168, false, [(3, 614727540), (4, 408876591)], 1⟩,
      ⟨5934132, false, [(4, 867433233), (5, 225581640)], 1⟩,
      ⟨8601184, false, [(5, 1075023705), (6, 68299583)], 1⟩,
      ⟨15047715, false, [(6, 1170262625), (7, 10652259)], 1⟩, ⟨34650814, true, [], 0⟩
    ]
  ]

private theorem valid113to114 : DualRows 113 114 :=
  DualRows.of_chunk rows113to114 rfl (by decide +kernel)

private noncomputable def rows114to115 : List (List LPEntry) :=
  [
    [
      ⟨1378035, false, [(0, 90391565), (1, 759954802)], 1⟩,
      ⟨2001574, false, [(1, 332214228), (2, 617064065)], 1⟩,
      ⟨2796206, false, [(2, 525609503), (3, 467339655)], 1⟩,
      ⟨4000962, false, [(3, 614720908), (4, 408880382)], 1⟩,
      ⟨5671910, false, [(4, 867427035), (5, 225585208)], 1⟩,
      ⟨8221881, false, [(5, 1075019849), (6, 68301367)], 1⟩,
      ⟨14387480, false, [(6, 1170261096), (7, 10652811)], 1⟩, ⟨33159149, true, [], 0⟩
    ]
  ]

private theorem valid114to115 : DualRows 114 115 :=
  DualRows.of_chunk rows114to115 rfl (by decide +kernel)

theorem cert_lp_shard4_rows : DualRows 94 115 :=
  (DualRows.join (DualRows.join (DualRows.join (DualRows.join valid94to95 valid95to96) (DualRows.join valid96to97 (DualRows.join valid97to98 valid98to99))) (DualRows.join (DualRows.join valid99to100 valid100to101) (DualRows.join valid101to102 (DualRows.join valid102to103 valid103to104)))) (DualRows.join (DualRows.join (DualRows.join valid104to105 valid105to106) (DualRows.join valid106to107 (DualRows.join valid107to108 valid108to109))) (DualRows.join (DualRows.join valid109to110 (DualRows.join valid110to111 valid111to112)) (DualRows.join valid112to113 (DualRows.join valid113to114 valid114to115)))))

end Av1324C30aLB
