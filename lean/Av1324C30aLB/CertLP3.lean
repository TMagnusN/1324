-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false
set_option maxRecDepth 4096

private noncomputable def rows73to74 : List (List LPEntry) :=
  [
    [
      ⟨8923932, false, [(0, 93848953), (1, 756409351)], 1⟩,
      ⟨12933364, false, [(1, 158441920), (2, 740800812)], 1⟩,
      ⟨18013846, false, [(2, 526874774), (3, 465764116)], 1⟩,
      ⟨25661931, false, [(3, 615974476), (4, 407276256)], 1⟩,
      ⟨36206574, false, [(4, 867974291), (5, 224477719)], 1⟩,
      ⟨52076222, false, [(5, 1074673007), (6, 67869968)], 1⟩,
      ⟨89449499, false, [(6, 1150725923), (7, 19051678)], 1⟩, ⟨195201382, false, [(7, 1194562900)], 814⟩
    ]
  ]

private theorem valid73to74 : ValidRows 73 74 :=
  ValidRows.of_chunk rows73to74 rfl (by decide +kernel)

private noncomputable def rows74to75 : List (List LPEntry) :=
  [
    [
      ⟨8503988, false, [(0, 93838502), (1, 756409351)], 1⟩,
      ⟨12326179, false, [(1, 158418392), (2, 740810472)], 1⟩,
      ⟨17170216, false, [(2, 526844749), (3, 465778603)], 1⟩,
      ⟨24464582, false, [(3, 615931742), (4, 407300685)], 1⟩,
      ⟨34524209, false, [(4, 867934666), (5, 224500529)], 1⟩,
      ⟨49673563, false, [(5, 1074648679), (6, 67881227)], 1⟩,
      ⟨85397996, false, [(6, 1150710634), (7, 19057773)], 1⟩, ⟨186720249, false, [(7, 1194562856)], 814⟩
    ]
  ]

private theorem valid74to75 : ValidRows 74 75 :=
  ValidRows.of_chunk rows74to75 rfl (by decide +kernel)

private noncomputable def rows75to76 : List (List LPEntry) :=
  [
    [
      ⟨8104608, false, [(0, 93828563), (1, 756409351)], 1⟩,
      ⟨11748633, false, [(1, 158396011), (2, 740819661)], 1⟩,
      ⟨16367636, false, [(2, 526816185), (3, 465792385)], 1⟩,
      ⟨23325223, false, [(3, 615891078), (4, 407323931)], 1⟩,
      ⟨32922912, false, [(4, 867896951), (5, 224522240)], 1⟩,
      ⟨47385671, false, [(5, 1074625513), (6, 67891949)], 1⟩,
      ⟨81535371, false, [(6, 1150696057), (7, 19063584)], 1⟩, ⟨178607890, false, [(7, 1194562814)], 815⟩
    ]
  ]

private theorem valid75to76 : ValidRows 75 76 :=
  ValidRows.of_chunk rows75to76 rfl (by decide +kernel)

private noncomputable def rows76to77 : List (List LPEntry) :=
  [
    [
      ⟨7724734, false, [(0, 93819109), (1, 756409351)], 1⟩,
      ⟨11199211, false, [(1, 158374721), (2, 740828402)], 1⟩,
      ⟨15604018, false, [(2, 526789008), (3, 465805498)], 1⟩,
      ⟨22240926, false, [(3, 615852379), (4, 407346053)], 1⟩,
      ⟨31398611, false, [(4, 867861049), (5, 224542907)], 1⟩,
      ⟨45206828, false, [(5, 1074603452), (6, 67902160)], 1⟩,
      ⟨77851143, false, [(6, 1169302397), (7, 10559920)], 1⟩, ⟨170848263, false, [(7, 1194562774)], 815⟩
    ]
  ]

private theorem valid76to77 : ValidRows 76 77 :=
  ValidRows.of_chunk rows76to77 rfl (by decide +kernel)

private noncomputable def rows77to78 : List (List LPEntry) :=
  [
    [
      ⟨7363369, false, [(0, 93810116), (1, 756409351)], 1⟩,
      ⟨10676479, false, [(1, 158354465), (2, 740836719)], 1⟩,
      ⟨14877388, false, [(2, 526763147), (3, 465817976)], 1⟩,
      ⟨21208915, false, [(3, 615815547), (4, 407367109)], 1⟩,
      ⟨29947447, false, [(4, 867826870), (5, 224562582)], 1⟩,
      ⟨43131543, false, [(5, 1074582438), (6, 67911885)], 1⟩,
      ⟨74335914, false, [(6, 1169294295), (7, 10562848)], 1⟩, ⟨163425944, false, [(7, 1194588899)], 357⟩
    ]
  ]

private theorem valid77to78 : ValidRows 77 78 :=
  ValidRows.of_chunk rows77to78 rfl (by decide +kernel)

private noncomputable def rows78to79 : List (List LPEntry) :=
  [
    [
      ⟨7019567, false, [(0, 93801560), (1, 756409351)], 1⟩,
      ⟨10179084, false, [(1, 158335190), (2, 740844632)], 1⟩,
      ⟨14185876, false, [(2, 526738536), (3, 465829851)], 1⟩,
      ⟨20226560, false, [(3, 615780485), (4, 407387153)], 1⟩,
      ⟨28565747, false, [(4, 867794327), (5, 224581315)], 1⟩,
      ⟨41154576, false, [(5, 1074562421), (6, 67921150)], 1⟩,
      ⟨70981785, false, [(6, 1169286565), (7, 10565643)], 1⟩, ⟨156326201, false, [(7, 1194588878)], 357⟩
    ]
  ]

private theorem valid78to79 : ValidRows 78 79 :=
  ValidRows.of_chunk rows78to79 rfl (by decide +kernel)

private noncomputable def rows79to80 : List (List LPEntry) :=
  [
    [
      ⟨6692438, false, [(0, 93793418), (1, 756409351)], 1⟩,
      ⟨9705744, false, [(1, 158316848), (2, 740852163)], 1⟩,
      ⟨13527711, false, [(2, 526715112), (3, 465841153)], 1⟩,
      ⟨19291366, false, [(3, 615747108), (4, 407406233)], 1⟩,
      ⟨27250015, false, [(4, 867763338), (5, 224599154)], 1⟩,
      ⟨39270987, false, [(5, 1074543349), (6, 67929977)], 1⟩,
      ⟨67781233, false, [(6, 1169279189), (7, 10568309)], 1⟩, ⟨149535015, false, [(7, 1194588859)], 357⟩
    ]
  ]

private theorem valid79to80 : ValidRows 79 80 :=
  ValidRows.of_chunk rows79to80 rfl (by decide +kernel)

private noncomputable def rows80to81 : List (List LPEntry) :=
  [
    [
      ⟨6381137, false, [(0, 93785671), (1, 756409351)], 1⟩,
      ⟨9255245, false, [(1, 158299391), (2, 740859330)], 1⟩,
      ⟨12901213, false, [(2, 526692815), (3, 465851912)], 1⟩,
      ⟨18400959, false, [(3, 615715329), (4, 407424399)], 1⟩,
      ⟨25996931, false, [(4, 867733825), (5, 224616144)], 1⟩,
      ⟨37476114, false, [(5, 1074525175), (6, 67938388)], 1⟩,
      ⟨64727096, false, [(6, 1169272150), (7, 10570854)], 1⟩, ⟨143038976, false, [(7, 1194588840)], 357⟩
    ]
  ]

private theorem valid80to81 : ValidRows 80 81 :=
  ValidRows.of_chunk rows80to81 rfl (by decide +kernel)

private noncomputable def rows81to82 : List (List LPEntry) :=
  [
    [
      ⟨6084864, false, [(0, 93778298), (1, 756409351)], 1⟩,
      ⟨8826434, false, [(1, 158282775), (2, 740866153)], 1⟩,
      ⟨12304787, false, [(2, 526671588), (3, 465862154)], 1⟩,
      ⟨17553084, false, [(3, 615685068), (4, 407441698)], 1⟩,
      ⟨24803347, false, [(4, 867705712), (5, 224632327)], 1⟩,
      ⟨35765554, false, [(5, 1074507855), (6, 67946404)], 1⟩,
      ⟨61812552, false, [(6, 1169265433), (7, 10573282)], 1⟩, ⟨136825258, false, [(7, 1194588822)], 357⟩
    ]
  ]

private theorem valid81to82 : ValidRows 81 82 :=
  ValidRows.of_chunk rows81to82 rfl (by decide +kernel)

private noncomputable def rows82to83 : List (List LPEntry) :=
  [
    [
      ⟨5802862, false, [(0, 93771280), (1, 756409351)], 1⟩,
      ⟨8418220, false, [(1, 158266956), (2, 740872647)], 1⟩,
      ⟨11736919, false, [(2, 526651378), (3, 465871905)], 1⟩,
      ⟨16745602, false, [(3, 615656249), (4, 407458173)], 1⟩,
      ⟨23666284, false, [(4, 867678931), (5, 224647744)], 1⟩,
      ⟨34135145, false, [(5, 1074491346), (6, 67954045)], 1⟩,
      ⟨59031104, false, [(6, 1169259022), (7, 10575599)], 1⟩, ⟨130881592, false, [(7, 1194593350)], 295⟩
    ]
  ]

private theorem valid82to83 : ValidRows 82 83 :=
  ValidRows.of_chunk rows82to83 rfl (by decide +kernel)

private noncomputable def rows83to84 : List (List LPEntry) :=
  [
    [
      ⟨5534411, false, [(0, 93764599), (1, 756409351)], 1⟩,
      ⟨8029564, false, [(1, 158251895), (2, 740878831)], 1⟩,
      ⟨11196171, false, [(2, 526632132), (3, 465881191)], 1⟩,
      ⟨15976483, false, [(3, 615628799), (4, 407473865)], 1⟩,
      ⟨22582920, false, [(4, 867653415), (5, 224662432)], 1⟩,
      ⟨32580951, false, [(5, 1074475609), (6, 67961328)], 1⟩,
      ⟨56376564, false, [(6, 1169252904), (7, 10577811)], 1⟩, ⟨125196220, false, [(7, 1194593346)], 295⟩
    ]
  ]

private theorem valid83to84 : ValidRows 83 84 :=
  ValidRows.of_chunk rows83to84 rfl (by decide +kernel)

private noncomputable def rows84to85 : List (List LPEntry) :=
  [
    [
      ⟨5278827, false, [(0, 93758239), (1, 756409351)], 1⟩,
      ⟨7659481, false, [(1, 158237555), (2, 740884719)], 1⟩,
      ⟨10681177, false, [(2, 526613804), (3, 465890035)], 1⟩,
      ⟨15243807, false, [(3, 615602649), (4, 407488813)], 1⟩,
      ⟨21550585, false, [(4, 867629100), (5, 224676429)], 1⟩,
      ⟨31099249, false, [(5, 1074460606), (6, 67968272)], 1⟩,
      ⟨53843039, false, [(6, 1169247065), (7, 10579921)], 1⟩, ⟨119757918, false, [(7, 1194593343)], 295⟩
    ]
  ]

private theorem valid84to85 : ValidRows 84 85 :=
  ValidRows.of_chunk rows84to85 rfl (by decide +kernel)

private noncomputable def rows85to86 : List (List LPEntry) :=
  [
    [
      ⟨5035463, false, [(0, 93752182), (1, 756409351)], 1⟩,
      ⟨7307036, false, [(1, 158223897), (2, 740890326)], 1⟩,
      ⟨10190646, false, [(2, 526596346), (3, 465898458)], 1⟩,
      ⟨14545753, false, [(3, 615577736), (4, 407503055)], 1⟩,
      ⟨20566755, false, [(4, 867605928), (5, 224689768)], 1⟩,
      ⟨29686512, false, [(5, 1074446302), (6, 67974892)], 1⟩,
      ⟨51424914, false, [(6, 1169241492), (7, 10581936)], 1⟩, ⟨114555948, false, [(7, 1194593340)], 295⟩
    ]
  ]

private theorem valid85to86 : ValidRows 85 86 :=
  ValidRows.of_chunk rows85to86 rfl (by decide +kernel)

private noncomputable def rows86to87 : List (List LPEntry) :=
  [
    [
      ⟨4803702, false, [(0, 93746414), (1, 756409351)], 1⟩,
      ⟨6971343, false, [(1, 158210889), (2, 740895667)], 1⟩,
      ⟨9723353, false, [(2, 526579715), (3, 465906483)], 1⟩,
      ⟨13880600, false, [(3, 615553996), (4, 407516626)], 1⟩,
      ⟨19629039, false, [(4, 867583843), (5, 224702482)], 1⟩,
      ⟨28339400, false, [(5, 1074432662), (6, 67981205)], 1⟩,
      ⟨49116841, false, [(6, 1169236173), (7, 10583859)], 1⟩, ⟨109580040, false, [(7, 1194593337)], 295⟩
    ]
  ]

private theorem valid86to87 : ValidRows 86 87 :=
  ValidRows.of_chunk rows86to87 rfl (by decide +kernel)

private noncomputable def rows87to88 : List (List LPEntry) :=
  [
    [
      ⟨4582962, false, [(0, 93740921), (1, 756409351)], 1⟩,
      ⟨6651562, false, [(1, 158198497), (2, 740900755)], 1⟩,
      ⟨9278137, false, [(2, 526563870), (3, 465914128)], 1⟩,
      ⟨13246719, false, [(3, 615531373), (4, 407529559)], 1⟩,
      ⟨18735174, false, [(4, 867562790), (5, 224714601)], 1⟩,
      ⟨27054746, false, [(5, 1074419654), (6, 67987226)], 1⟩,
      ⟨46913725, false, [(6, 1169231095), (7, 10585694)], 1⟩, ⟨104820371, false, [(7, 1194593334)], 295⟩
    ]
  ]

private theorem valid87to88 : ValidRows 87 88 :=
  ValidRows.of_chunk rows87to88 rfl (by decide +kernel)

private noncomputable def rows88to89 : List (List LPEntry) :=
  [
    [
      ⟨4372690, false, [(0, 93735688), (1, 756409351)], 1⟩,
      ⟨6346899, false, [(1, 158186691), (2, 740905602)], 1⟩,
      ⟨8853902, false, [(2, 526548771), (3, 465921413)], 1⟩,
      ⟨12642567, false, [(3, 615509811), (4, 407541885)], 1⟩,
      ⟨17883019, false, [(4, 867542719), (5, 224726154)], 1⟩,
      ⟨25829548, false, [(5, 1074407248), (6, 67992967)], 1⟩,
      ⟨44810713, false, [(6, 1169226248), (7, 10587446)], 1⟩, ⟨100267534, true, [], 0⟩
    ]
  ]

private theorem valid88to89 : ValidRows 88 89 :=
  ValidRows.of_chunk rows88to89 rfl (by decide +kernel)

private noncomputable def rows89to90 : List (List LPEntry) :=
  [
    [
      ⟨4172363, false, [(0, 93730703), (1, 756409351)], 1⟩,
      ⟨6056602, false, [(1, 158175442), (2, 740910220)], 1⟩,
      ⟨8449609, false, [(2, 526534382), (3, 465928356)], 1⟩,
      ⟨12066684, false, [(3, 615489257), (4, 407553634)], 1⟩,
      ⟨17070543, false, [(4, 867523583), (5, 224737170)], 1⟩,
      ⟨24660958, false, [(5, 1074395416), (6, 67998444)], 1⟩,
      ⟨42803179, false, [(6, 1169221622), (7, 10589119)], 1⟩, ⟨95912448, true, [], 0⟩
    ]
  ]

private theorem valid89to90 : ValidRows 89 90 :=
  ValidRows.of_chunk rows89to90 rfl (by decide +kernel)

private noncomputable def rows90to91 : List (List LPEntry) :=
  [
    [
      ⟨3981486, false, [(0, 93725952), (1, 756409351)], 1⟩,
      ⟨5779958, false, [(1, 158164722), (2, 740914622)], 1⟩,
      ⟨8064275, false, [(2, 526520668), (3, 465934973)], 1⟩,
      ⟨11517688, false, [(3, 615469663), (4, 407564835)], 1⟩,
      ⟨16295824, false, [(4, 867505336), (5, 224747674)], 1⟩,
      ⟨23546273, false, [(5, 1074384129), (6, 68003667)], 1⟩,
      ⟨40886716, false, [(6, 1169217205), (7, 10590716)], 1⟩, ⟨91746524, true, [], 0⟩
    ]
  ]

private theorem valid90to91 : ValidRows 90 91 :=
  ValidRows.of_chunk rows90to91 rfl (by decide +kernel)

private noncomputable def rows91to92 : List (List LPEntry) :=
  [
    [
      ⟨3799589, false, [(0, 93721425), (1, 756409351)], 1⟩,
      ⟨5516295, false, [(1, 158154505), (2, 740918817)], 1⟩,
      ⟨7696969, false, [(2, 526507596), (3, 465941281)], 1⟩,
      ⟨10994269, false, [(3, 615450983), (4, 407575514)], 1⟩,
      ⟨15557038, false, [(4, 867487935), (5, 224757691)], 1⟩,
      ⟨22482927, false, [(5, 1074373362), (6, 68008650)], 1⟩,
      ⟨39057124, false, [(6, 1169212988), (7, 10592240)], 1⟩, ⟨87761545, true, [], 0⟩
    ]
  ]

private theorem valid91to92 : ValidRows 91 92 :=
  ValidRows.of_chunk rows91to92 rfl (by decide +kernel)

private noncomputable def rows92to93 : List (List LPEntry) :=
  [
    [
      ⟨3626231, false, [(0, 93717111), (1, 756409351)], 1⟩,
      ⟨5264974, false, [(1, 158144766), (2, 740922815)], 1⟩,
      ⟨7346810, false, [(2, 526495133), (3, 465947294)], 1⟩,
      ⟨10495186, false, [(3, 615433170), (4, 407585697)], 1⟩,
      ⟨14852458, false, [(4, 867471341), (5, 224767244)], 1⟩,
      ⟨21468483, false, [(5, 1074363091), (6, 68013404)], 1⟩,
      ⟨37310401, false, [(6, 1169208963), (7, 10593695)], 1⟩, ⟨83949652, true, [], 0⟩
    ]
  ]

private theorem valid92to93 : ValidRows 92 93 :=
  ValidRows.of_chunk rows92to93 rfl (by decide +kernel)

private noncomputable def rows93to94 : List (List LPEntry) :=
  [
    [
      ⟨3460990, false, [(0, 93712999), (1, 756409351)], 1⟩,
      ⟨5025391, false, [(1, 158135482), (2, 740926627)], 1⟩,
      ⟨7012963, false, [(2, 526483252), (3, 465953027)], 1⟩,
      ⟨10019263, false, [(3, 615416184), (4, 407595407)], 1⟩,
      ⟨14180443, false, [(4, 867455513), (5, 224776355)], 1⟩,
      ⟨20500626, false, [(5, 1074353291), (6, 68017940)], 1⟩,
      ⟨35642733, false, [(6, 1169205119), (7, 10595085)], 1⟩, ⟨80303328, true, [], 0⟩
    ]
  ]

private theorem valid93to94 : ValidRows 93 94 :=
  ValidRows.of_chunk rows93to94 rfl (by decide +kernel)

theorem cert_lp_shard3_rows : ValidRows 73 94 :=
  (ValidRows.join (ValidRows.join (ValidRows.join (ValidRows.join valid73to74 valid74to75) (ValidRows.join valid75to76 (ValidRows.join valid76to77 valid77to78))) (ValidRows.join (ValidRows.join valid78to79 valid79to80) (ValidRows.join valid80to81 (ValidRows.join valid81to82 valid82to83)))) (ValidRows.join (ValidRows.join (ValidRows.join valid83to84 valid84to85) (ValidRows.join valid85to86 (ValidRows.join valid86to87 valid87to88))) (ValidRows.join (ValidRows.join valid88to89 (ValidRows.join valid89to90 valid90to91)) (ValidRows.join valid91to92 (ValidRows.join valid92to93 valid93to94)))))

end Av1324C30aLB
