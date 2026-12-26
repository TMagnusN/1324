-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false
set_option maxRecDepth 4096

private noncomputable def rows10to11 : List (List LPEntry) :=
  [
    [
      ⟨754651228, false, [(1, 719840399), (2, 101044113)], 1⟩, ⟨927916289, false, [(2, 877403779)], 1⟩,
      ⟨1117475878, false, [(2, 149225078), (3, 762098352)], 1⟩,
      ⟨1359566748, false, [(3, 194626260), (4, 747442255)], 1⟩,
      ⟨1639232860, false, [(4, 286584599), (5, 683873646)], 1⟩,
      ⟨1986846712, false, [(5, 578594982), (6, 422699129)], 1⟩,
      ⟨2604473685, false, [(6, 923216201), (7, 162352810)], 1⟩,
      ⟨3654106026, false, [(7, 1106594866)], 26934079⟩
    ]
  ]

private theorem valid10to11 : ValidRows 10 11 :=
  ValidRows.of_chunk rows10to11 rfl (by decide +kernel)

private noncomputable def rows11to12 : List (List LPEntry) :=
  [
    [
      ⟨621585628, false, [(1, 835088522), (2, 1238990)], 1⟩,
      ⟨782937609, false, [(2, 872663189), (3, 1915043)], 1⟩,
      ⟨960939709, false, [(2, 141146930), (3, 766682527)], 1⟩,
      ⟨1190658166, false, [(3, 184345694), (4, 754219580)], 1⟩,
      ⟨1461936912, false, [(4, 275067901), (5, 691981968)], 1⟩,
      ⟨1797411370, false, [(5, 786284842), (6, 262048121)], 1⟩,
      ⟨2398363577, false, [(6, 917625023), (7, 165650117)], 1⟩,
      ⟨3445627798, false, [(7, 1144575785)], 12072412⟩
    ]
  ]

private theorem valid11to12 : ValidRows 11 12 :=
  ValidRows.of_chunk rows11to12 rfl (by decide +kernel)

private noncomputable def rows12to13 : List (List LPEntry) :=
  [
    [
      ⟨523290218, false, [(1, 830869344), (2, 3122140)], 1⟩,
      ⟨671988792, false, [(2, 866937603), (3, 5164189)], 1⟩,
      ⟨838106511, false, [(2, 134808044), (3, 770279707)], 1⟩,
      ⟨1057176189, false, [(3, 176221357), (4, 759575440)], 1⟩,
      ⟨1314666428, false, [(4, 550248994), (5, 465898972)], 1⟩,
      ⟨1633312208, false, [(5, 780680189), (6, 265424174)], 1⟩,
      ⟨2217831379, false, [(6, 912727701), (7, 168538234)], 1⟩,
      ⟨3253568842, false, [(7, 1143379029)], 12361104⟩
    ]
  ]

private theorem valid12to13 : ValidRows 12 13 :=
  ValidRows.of_chunk rows12to13 rfl (by decide +kernel)

private noncomputable def rows13to14 : List (List LPEntry) :=
  [
    [
      ⟨448402158, false, [(1, 827654891), (2, 4556851)], 1⟩,
      ⟨585315408, false, [(2, 862464768), (3, 7702427)], 1⟩,
      ⟨741567710, false, [(2, 129826098), (3, 773106854)], 1⟩,
      ⟨946786491, false, [(3, 440970613), (4, 544796191)], 1⟩,
      ⟨1187431059, false, [(4, 544355470), (5, 469778961)], 1⟩,
      ⟨1491207363, false, [(5, 775826731), (6, 268347733)], 1⟩,
      ⟨2058939005, false, [(6, 908417405), (7, 171080161)], 1⟩,
      ⟨3076991098, false, [(7, 1142278740)], 12626525⟩
    ]
  ]

private theorem valid13to14 : ValidRows 13 14 :=
  ValidRows.of_chunk rows13to14 rfl (by decide +kernel)

private noncomputable def rows14to15 : List (List LPEntry) :=
  [
    [
      ⟨390099609, false, [(1, 825152345), (2, 5673815)], 1⟩, ⟨517384315, false, [(2, 871320796)], 1⟩,
      ⟨662391292, false, [(2, 357413773), (3, 593788629)], 1⟩,
      ⟨851529550, false, [(3, 436530912), (4, 547521660)], 1⟩,
      ⟨1077679572, false, [(4, 539271798), (5, 473125785)], 1⟩,
      ⟨1367940474, false, [(5, 771616666), (6, 270883734)], 1⟩,
      ⟨1916480130, false, [(6, 1018986326), (7, 96001270)], 1⟩,
      ⟨2914946271, false, [(7, 1141269008)], 12870101⟩
    ]
  ]

private theorem valid14to15 : ValidRows 14 15 :=
  ValidRows.of_chunk rows14to15 rfl (by decide +kernel)

private noncomputable def rows15to16 : List (List LPEntry) :=
  [
    [
      ⟨344508903, false, [(1, 823195435), (2, 6547245)], 1⟩, ⟨461722938, false, [(2, 870527444)], 1⟩,
      ⟨593931278, false, [(2, 354479841), (3, 595323865)], 1⟩,
      ⟨769535246, false, [(3, 432709351), (4, 549867661)], 1⟩,
      ⟨982966745, false, [(4, 534884714), (5, 476014012)], 1⟩,
      ⟨1260250803, false, [(5, 767938626), (6, 273099260)], 1⟩,
      ⟨1787173556, false, [(6, 1016844093), (7, 97146812)], 1⟩,
      ⟨2763945715, false, [(7, 1164555333)], 5717999⟩
    ]
  ]

private theorem valid15to16 : ValidRows 15 16 :=
  ValidRows.of_chunk rows15to16 rfl (by decide +kernel)

private noncomputable def rows16to17 : List (List LPEntry) :=
  [
    [
      ⟨307204031, false, [(1, 830923585)], 1⟩, ⟨413594349, false, [(1, 173967743), (2, 734426334)], 1⟩,
      ⟨535026874, false, [(2, 351955426), (3, 596644814)], 1⟩,
      ⟨698986896, false, [(3, 429421259), (4, 551886174)], 1⟩,
      ⟨900888247, false, [(4, 531082850), (5, 478516961)], 1⟩,
      ⟨1165277787, false, [(5, 764694912), (6, 275053164)], 1⟩,
      ⟨1669662286, false, [(6, 1014897273), (7, 98187857)], 1⟩,
      ⟨2622802891, false, [(7, 1164068298)], 5810624⟩
    ]
  ]

private theorem valid16to17 : ValidRows 16 17 :=
  ValidRows.of_chunk rows16to17 rfl (by decide +kernel)

private noncomputable def rows17to18 : List (List LPEntry) :=
  [
    [
      ⟨274986649, false, [(1, 830333650)], 1⟩, ⟨371999521, false, [(1, 172355922), (2, 735088104)], 1⟩,
      ⟨484428079, false, [(2, 349786957), (3, 597779507)], 1⟩,
      ⟨638126109, false, [(3, 426584682), (4, 553627508)], 1⟩,
      ⟨829238809, false, [(4, 527764058), (5, 480701880)], 1⟩,
      ⟨1079678912, false, [(5, 914895368), (6, 169055980)], 1⟩,
      ⟨1562690145, false, [(6, 1013125056), (7, 99135536)], 1⟩,
      ⟨2490980966, false, [(7, 1163613427)], 5897132⟩
    ]
  ]

private theorem valid17to18 : ValidRows 17 18 :=
  ValidRows.of_chunk rows17to18 rfl (by decide +kernel)

private noncomputable def rows18to19 : List (List LPEntry) :=
  [
    [
      ⟨247179812, false, [(1, 829824476)], 1⟩, ⟨336284493, false, [(1, 170971946), (2, 735656327)], 1⟩,
      ⟨440899841, false, [(2, 347921504), (3, 598755641)], 1⟩,
      ⟨585320551, false, [(3, 424123540), (4, 555138368)], 1⟩,
      ⟨765733230, false, [(4, 524822489), (5, 482638456)], 1⟩,
      ⟨1002182816, false, [(5, 913130499), (6, 170029680)], 1⟩,
      ⟨1465147900, false, [(6, 1011509066), (7, 99999673)], 1⟩,
      ⟨2367957411, false, [(7, 1163188915)], 5977867⟩
    ]
  ]

private theorem valid18to19 : ValidRows 18 19 :=
  ValidRows.of_chunk rows18to19 rfl (by decide +kernel)

private noncomputable def rows19to20 : List (List LPEntry) :=
  [
    [
      ⟨223310774, false, [(0, 99184300), (1, 756409351)], 1⟩,
      ⟨305606515, false, [(1, 169783158), (2, 736144410)], 1⟩,
      ⟨403282448, false, [(2, 346309368), (3, 599599222)], 1⟩,
      ⟨538958877, false, [(3, 421962732), (4, 556464857)], 1⟩,
      ⟨708789516, false, [(4, 733284606), (5, 322977314)], 1⟩,
      ⟨931991918, false, [(5, 911531996), (6, 170911593)], 1⟩,
      ⟨1376058436, false, [(6, 1010033113), (7, 100788927)], 1⟩,
      ⟨2252846780, false, [(7, 1176995029)], 2642833⟩
    ]
  ]

private theorem valid19to20 : ValidRows 19 20 :=
  ValidRows.of_chunk rows19to20 rfl (by decide +kernel)

private noncomputable def rows20to21 : List (List LPEntry) :=
  [
    [
      ⟨202742625, false, [(0, 98672430), (1, 756409351)], 1⟩,
      ⟨279147289, false, [(1, 168757849), (2, 736565374)], 1⟩,
      ⟨370455633, false, [(2, 344902537), (3, 600335373)], 1⟩,
      ⟨497761913, false, [(3, 420042638), (4, 557643575)], 1⟩,
      ⟨657016968, false, [(4, 731574572), (5, 324030033)], 1⟩,
      ⟨868367723, false, [(5, 910083040), (6, 171710999)], 1⟩,
      ⟨1294242223, false, [(6, 1082577399), (7, 56215354)], 1⟩,
      ⟨2144235379, false, [(7, 1176787486)], 2673951⟩
    ]
  ]

private theorem valid20to21 : ValidRows 20 21 :=
  ValidRows.of_chunk rows20to21 rfl (by decide +kernel)

private noncomputable def rows21to22 : List (List LPEntry) :=
  [
    [
      ⟨185020191, false, [(0, 98231380), (1, 756409351)], 1⟩,
      ⟨256120258, false, [(1, 167865540), (2, 736931732)], 1⟩,
      ⟨341476812, false, [(2, 343660617), (3, 600985232)], 1⟩,
      ⟨460657507, false, [(3, 418313290), (4, 558705197)], 1⟩,
      ⟨610028996, false, [(4, 730022572), (5, 324985465)], 1⟩,
      ⟨810591206, false, [(5, 908767258), (6, 172436932)], 1⟩,
      ⟨1218274337, false, [(6, 1081808767), (7, 56588047)], 1⟩,
      ⟨2041791373, false, [(7, 1176591729)], 2703302⟩
    ]
  ]

private theorem valid21to22 : ValidRows 21 22 :=
  ValidRows.of_chunk rows21to22 rfl (by decide +kernel)

private noncomputable def rows22to23 : List (List LPEntry) :=
  [
    [
      ⟨169622487, false, [(0, 97848184), (1, 756409351)], 1⟩,
      ⟨235852341, false, [(1, 167080147), (2, 737254192)], 1⟩,
      ⟨315557577, false, [(2, 342549818), (3, 601566479)], 1⟩,
      ⟨427100279, false, [(3, 416749267), (4, 559665329)], 1⟩,
      ⟨567402211, false, [(4, 728614620), (5, 325852218)], 1⟩,
      ⟨757926496, false, [(5, 907567890), (6, 173098637)], 1⟩,
      ⟨1147696011, false, [(6, 1081094666), (7, 56934298)], 1⟩,
      ⟨1945195786, false, [(7, 1176407147)], 2730978⟩
    ]
  ]

private theorem valid22to23 : ValidRows 22 23 :=
  ValidRows.of_chunk rows22to23 rfl (by decide +kernel)

private noncomputable def rows23to24 : List (List LPEntry) :=
  [
    [
      ⟨156094541, false, [(0, 97511520), (1, 756409351)], 1⟩,
      ⟨217780042, false, [(1, 166379836), (2, 737541721)], 1⟩,
      ⟨292210262, false, [(2, 341549243), (3, 602090049)], 1⟩,
      ⟨396710079, false, [(3, 415332851), (4, 560534846)], 1⟩,
      ⟨528688415, false, [(4, 727335913), (5, 326639407)], 1⟩,
      ⟨709762280, false, [(5, 906471014), (6, 173703797)], 1⟩,
      ⟨1082086687, false, [(6, 1080430840), (7, 57256172)], 1⟩,
      ⟨1854142495, false, [(7, 1176233156)], 2757066⟩
    ]
  ]

private theorem valid23to24 : ValidRows 23 24 :=
  ValidRows.of_chunk rows23to24 rfl (by decide +kernel)

private noncomputable def rows24to25 : List (List LPEntry) :=
  [
    [
      ⟨144054847, false, [(0, 97211894), (1, 756409351)], 1⟩,
      ⟨201534853, false, [(1, 165750327), (2, 737800180)], 1⟩,
      ⟨271112384, false, [(2, 340645069), (3, 602563175)], 1⟩,
      ⟨369009609, false, [(3, 628228620), (4, 400271118)], 1⟩,
      ⟨493458816, false, [(4, 726172289), (5, 327355749)], 1⟩,
      ⟨665586584, false, [(5, 905464972), (6, 174258842)], 1⟩,
      ⟨1021061116, false, [(6, 1079813393), (7, 57555559)], 1⟩,
      ⟨1768079659, false, [(7, 1184347441)], 1214462⟩
    ]
  ]

private theorem valid24to25 : ValidRows 24 25 :=
  ValidRows.of_chunk rows24to25 rfl (by decide +kernel)

private noncomputable def rows25to26 : List (List LPEntry) :=
  [
    [
      ⟨133247310, false, [(0, 96942932), (1, 756409351)], 1⟩,
      ⟨186873607, false, [(1, 165182196), (2, 738033439)], 1⟩,
      ⟨251941164, false, [(2, 339823464), (3, 602993096)], 1⟩,
      ⟨343720999, false, [(3, 627326065), (4, 400787068)], 1⟩,
      ⟨461323421, false, [(4, 725110865), (5, 328009175)], 1⟩,
      ⟨624967009, false, [(5, 904539916), (6, 174769206)], 1⟩,
      ⟨964254557, false, [(6, 1079238632), (7, 57834247)], 1⟩,
      ⟨1686422392, false, [(7, 1184261032)], 1224676⟩
    ]
  ]

private theorem valid25to26 : ValidRows 25 26 :=
  ValidRows.of_chunk rows25to26 rfl (by decide +kernel)

private noncomputable def rows26to27 : List (List LPEntry) :=
  [
    [
      ⟨123502519, false, [(0, 96700417), (1, 756409351)], 1⟩,
      ⟨173570502, false, [(1, 164666693), (2, 738245090)], 1⟩,
      ⟨234471182, false, [(2, 339074768), (3, 603384865)], 1⟩,
      ⟨320652441, false, [(3, 626502743), (4, 401257723)], 1⟩,
      ⟨431937025, false, [(4, 724140240), (5, 328606705)], 1⟩,
      ⟨587533572, false, [(5, 903687420), (6, 175239539)], 1⟩,
      ⟨911319383, false, [(6, 1078703042), (7, 58093943)], 1⟩,
      ⟨1608956190, false, [(7, 1184179059)], 1234366⟩
    ]
  ]

private theorem valid26to27 : ValidRows 26 27 :=
  ValidRows.of_chunk rows26to27 rfl (by decide +kernel)

private noncomputable def rows27to28 : List (List LPEntry) :=
  [
    [
      ⟨114668846, false, [(0, 96480578), (1, 756409351)], 1⟩,
      ⟨161460323, false, [(1, 164197418), (2, 738437762)], 1⟩,
      ⟨218546040, false, [(2, 338392278), (3, 603741991)], 1⟩,
      ⟨299593767, false, [(3, 625751155), (4, 401687372)], 1⟩,
      ⟨404997972, false, [(4, 723250450), (5, 329154471)], 1⟩,
      ⟨552965252, false, [(5, 902900173), (6, 175673872)], 1⟩,
      ⟨861940816, false, [(6, 1078203437), (7, 58336190)], 1⟩,
      ⟨1535475854, false, [(7, 1184101303)], 1243557⟩
    ]
  ]

private theorem valid27to28 : ValidRows 27 28 :=
  ValidRows.of_chunk rows27to28 rfl (by decide +kernel)

private noncomputable def rows28to29 : List (List LPEntry) :=
  [
    [
      ⟨106633182, false, [(0, 96280598), (1, 756409351)], 1⟩,
      ⟨150427225, false, [(1, 163769879), (2, 738613298)], 1⟩,
      ⟨204019727, false, [(2, 337769736), (3, 604067748)], 1⟩,
      ⟨280340014, false, [(3, 625063985), (4, 402080196)], 1⟩,
      ⟨380243658, false, [(4, 722432821), (5, 329657814)], 1⟩,
      ⟨520760241, false, [(5, 1008509884), (6, 107534672)], 1⟩,
      ⟨815833780, false, [(6, 1077736933), (7, 58562387)], 1⟩,
      ⟨1465785218, false, [(7, 1184027558)], 1252274⟩
    ]
  ]

private theorem valid28to29 : ValidRows 28 29 :=
  ValidRows.of_chunk rows28to29 rfl (by decide +kernel)

private noncomputable def rows29to30 : List (List LPEntry) :=
  [
    [
      ⟨99315632, false, [(0, 96098489), (1, 756409351)], 1⟩,
      ⟨140368334, false, [(1, 163380092), (2, 738773334)], 1⟩,
      ⟨190751911, false, [(2, 337201129), (3, 604365283)], 1⟩,
      ⟨262701854, false, [(3, 624434476), (4, 402440058)], 1⟩,
      ⟨357386911, false, [(4, 721677869), (5, 330122572)], 1⟩,
      ⟨490743689, false, [(5, 1008054074), (6, 107765001)], 1⟩,
      ⟨772739998, false, [(6, 1077300916), (7, 58773802)], 1⟩,
      ⟨1399595003, false, [(7, 1188716037)], 550340⟩
    ]
  ]

private theorem valid29to30 : ValidRows 29 30 :=
  ValidRows.of_chunk rows29to30 rfl (by decide +kernel)

private noncomputable def rows30to31 : List (List LPEntry) :=
  [
    [
      ⟨92646917, false, [(0, 95932528), (1, 756409351)], 1⟩,
      ⟨131186072, false, [(1, 163024275), (2, 738919423)], 1⟩,
      ⟨178611661, false, [(2, 336680845), (3, 604637532)], 1⟩,
      ⟨246490231, false, [(3, 623855880), (4, 402770815)], 1⟩,
      ⟨336213285, false, [(4, 720978510), (5, 330553107)], 1⟩,
      ⟨462762362, false, [(5, 1007629169), (6, 107979713)], 1⟩,
      ⟨732224304, false, [(6, 1124236646), (7, 32657287)], 1⟩,
      ⟨1336578899, false, [(7, 1188679110)], 553782⟩
    ]
  ]

private theorem valid30to31 : ValidRows 30 31 :=
  ValidRows.of_chunk rows30to31 rfl (by decide +kernel)

theorem cert_lp_shard0_rows : ValidRows 10 31 :=
  (ValidRows.join (ValidRows.join (ValidRows.join (ValidRows.join valid10to11 valid11to12) (ValidRows.join valid12to13 (ValidRows.join valid13to14 valid14to15))) (ValidRows.join (ValidRows.join valid15to16 valid16to17) (ValidRows.join valid17to18 (ValidRows.join valid18to19 valid19to20)))) (ValidRows.join (ValidRows.join (ValidRows.join valid20to21 valid21to22) (ValidRows.join valid22to23 (ValidRows.join valid23to24 valid24to25))) (ValidRows.join (ValidRows.join valid25to26 (ValidRows.join valid26to27 valid27to28)) (ValidRows.join valid28to29 (ValidRows.join valid29to30 valid30to31)))))

end Av1324C30aLB
