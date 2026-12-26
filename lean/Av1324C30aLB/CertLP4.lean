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
      ⟨3303470, false, [(0, 93709079), (1, 756409351)], 1⟩,
      ⟨4796974, false, [(1, 158126631), (2, 740930261)], 1⟩,
      ⟨6694636, false, [(2, 526471922), (3, 465958493)], 1⟩,
      ⟨9565386, false, [(3, 615399985), (4, 407604667)], 1⟩,
      ⟨13539437, false, [(4, 867440415), (5, 224785046)], 1⟩,
      ⟨19577156, false, [(5, 1074343940), (6, 68022268)], 1⟩,
      ⟨34050485, false, [(6, 1169201449), (7, 10596411)], 1⟩, ⟨76815380, true, [], 0⟩
    ]
  ]

private theorem valid94to95 : ValidRows 94 95 :=
  ValidRows.of_chunk rows94to95 rfl (by decide +kernel)

private noncomputable def rows95to96 : List (List LPEntry) :=
  [
    [
      ⟨3153294, false, [(0, 93705341), (1, 756409351)], 1⟩,
      ⟨4579181, false, [(1, 158118191), (2, 740933726)], 1⟩,
      ⟨6391080, false, [(2, 526461119), (3, 465963706)], 1⟩,
      ⟨9132496, false, [(3, 615384536), (4, 407613499)], 1⟩,
      ⟨12927962, false, [(4, 867426013), (5, 224793336)], 1⟩,
      ⟨18695983, false, [(5, 1074335018), (6, 68026397)], 1⟩,
      ⟨32530193, false, [(6, 1169197946), (7, 10597678)], 1⟩, ⟨73478930, true, [], 0⟩
    ]
  ]

private theorem valid95to96 : ValidRows 95 96 :=
  ValidRows.of_chunk rows95to96 rfl (by decide +kernel)

private noncomputable def rows96to97 : List (List LPEntry) :=
  [
    [
      ⟨3010104, false, [(0, 93701778), (1, 756409351)], 1⟩,
      ⟨4371499, false, [(1, 158110143), (2, 740937030)], 1⟩,
      ⟨6101584, false, [(2, 526450816), (3, 465968677)], 1⟩,
      ⟨8719589, false, [(3, 615369799), (4, 407621923)], 1⟩,
      ⟨12344616, false, [(4, 867412274), (5, 224801245)], 1⟩,
      ⟨17855119, false, [(5, 1074326504), (6, 68030338)], 1⟩,
      ⟨31078554, false, [(6, 1169194600), (7, 10598887)], 1⟩, ⟨70287398, true, [], 0⟩
    ]
  ]

private theorem valid96to97 : ValidRows 96 97 :=
  ValidRows.of_chunk rows96to97 rfl (by decide +kernel)

private noncomputable def rows97to98 : List (List LPEntry) :=
  [
    [
      ⟨2873564, false, [(0, 93698380), (1, 756409351)], 1⟩,
      ⟨4173439, false, [(1, 158102469), (2, 740940181)], 1⟩,
      ⟨5825473, false, [(2, 526440989), (3, 465973419)], 1⟩,
      ⟨8325713, false, [(3, 615355741), (4, 407629959)], 1⟩,
      ⟨11788066, false, [(4, 867399165), (5, 224808791)], 1⟩,
      ⟨17052674, false, [(5, 1074318379), (6, 68034098)], 1⟩,
      ⟨29692421, false, [(6, 1169191405), (7, 10600042)], 1⟩, ⟨67234489, true, [], 0⟩
    ]
  ]

private theorem valid97to98 : ValidRows 97 98 :=
  ValidRows.of_chunk rows97to98 rfl (by decide +kernel)

private noncomputable def rows98to99 : List (List LPEntry) :=
  [
    [
      ⟨2743352, false, [(0, 93695139), (1, 756409351)], 1⟩,
      ⟨3984541, false, [(1, 158095149), (2, 740943187)], 1⟩,
      ⟨5562106, false, [(2, 526431616), (3, 465977941)], 1⟩,
      ⟨7949963, false, [(3, 615342331), (4, 407637626)], 1⟩,
      ⟨11257046, false, [(4, 867386658), (5, 224815991)], 1⟩,
      ⟨16286850, false, [(5, 1074310624), (6, 68037687)], 1⟩,
      ⟨28368794, false, [(6, 1169188355), (7, 10601145)], 1⟩, ⟨64314182, true, [], 0⟩
    ]
  ]

private theorem valid98to99 : ValidRows 98 99 :=
  ValidRows.of_chunk rows98to99 rfl (by decide +kernel)

private noncomputable def rows99to100 : List (List LPEntry) :=
  [
    [
      ⟨2619165, false, [(0, 93692049), (1, 756409351)], 1⟩,
      ⟨3804365, false, [(1, 158088167), (2, 740946053)], 1⟩,
      ⟨5310877, false, [(2, 526422674), (3, 465982256)], 1⟩,
      ⟨7591479, false, [(3, 615329536), (4, 407644940)], 1⟩,
      ⟨10750353, false, [(4, 867374724), (5, 224822861)], 1⟩,
      ⟨15555936, false, [(5, 1074303224), (6, 68041112)], 1⟩,
      ⟨27104813, false, [(6, 1169185442), (7, 10602198)], 1⟩, ⟨61520718, true, [], 0⟩
    ]
  ]

private theorem valid99to100 : ValidRows 99 100 :=
  ValidRows.of_chunk rows99to100 rfl (by decide +kernel)

private noncomputable def rows100to101 : List (List LPEntry) :=
  [
    [
      ⟨2500714, false, [(0, 93689101), (1, 756409351)], 1⟩,
      ⟨3632496, false, [(1, 158081507), (2, 740948788)], 1⟩,
      ⟨5071209, false, [(2, 526414145), (3, 465986371)], 1⟩,
      ⟨7249445, false, [(3, 615317329), (4, 407651918)], 1⟩,
      ⟨10266843, false, [(4, 867363336), (5, 224829416)], 1⟩,
      ⟨14858305, false, [(5, 1074296160), (6, 68044382)], 1⟩,
      ⟨25897750, false, [(6, 1169182660), (7, 10603203)], 1⟩, ⟨58848587, true, [], 0⟩
    ]
  ]

private theorem valid100to101 : ValidRows 100 101 :=
  ValidRows.of_chunk rows100to101 rfl (by decide +kernel)

private noncomputable def rows101to102 : List (List LPEntry) :=
  [
    [
      ⟨2387725, false, [(0, 93686289), (1, 756409351)], 1⟩,
      ⟨3468538, false, [(1, 158075153), (2, 740951396)], 1⟩,
      ⟨4842553, false, [(2, 526406007), (3, 465990298)], 1⟩,
      ⟨6923085, false, [(3, 615305681), (4, 407658576)], 1⟩,
      ⟨9805427, false, [(4, 867352469), (5, 224835672)], 1⟩,
      ⟨14192408, false, [(5, 1074289417), (6, 68047502)], 1⟩,
      ⟨24745006, false, [(6, 1169180003), (7, 10604164)], 1⟩, ⟨56292519, true, [], 0⟩
    ]
  ]

private theorem valid101to102 : ValidRows 101 102 :=
  ValidRows.of_chunk rows101to102 rfl (by decide +kernel)

private noncomputable def rows102to103 : List (List LPEntry) :=
  [
    [
      ⟨2279938, false, [(0, 93683607), (1, 756409351)], 1⟩,
      ⟨3312116, false, [(1, 158069092), (2, 740953885)], 1⟩,
      ⟨4624388, false, [(2, 526398242), (3, 465994044)], 1⟩,
      ⟨6611662, false, [(3, 615294566), (4, 407664930)], 1⟩,
      ⟨9365072, false, [(4, 867342097), (5, 224841643)], 1⟩,
      ⟨13556771, false, [(5, 1074282981), (6, 68050481)], 1⟩,
      ⟨23644102, false, [(6, 1169177466), (7, 10605081)], 1⟩, ⟨53847473, true, [], 0⟩
    ]
  ]

private theorem valid102to103 : ValidRows 102 103 :=
  ValidRows.of_chunk rows102to103 rfl (by decide +kernel)

private noncomputable def rows103to104 : List (List LPEntry) :=
  [
    [
      ⟨2177107, false, [(0, 93681048), (1, 756409351)], 1⟩,
      ⟨3162874, false, [(1, 158063309), (2, 740956259)], 1⟩,
      ⟨4416220, false, [(2, 526390833), (3, 465997619)], 1⟩,
      ⟨6314474, false, [(3, 615283960), (4, 407670994)], 1⟩,
      ⟨8944793, false, [(4, 867332198), (5, 224847341)], 1⟩,
      ⟨12949991, false, [(5, 1074276837), (6, 68053325)], 1⟩,
      ⟨22592673, false, [(6, 1169175043), (7, 10605957)], 1⟩, ⟨51508627, true, [], 0⟩
    ]
  ]

private theorem valid103to104 : ValidRows 103 104 :=
  ValidRows.of_chunk rows103to104 rfl (by decide +kernel)

private noncomputable def rows104to105 : List (List LPEntry) :=
  [
    [
      ⟨2078996, false, [(0, 93678606), (1, 756409351)], 1⟩,
      ⟨3020472, false, [(1, 158057791), (2, 740958525)], 1⟩,
      ⟨4217579, false, [(2, 526383764), (3, 466001030)], 1⟩,
      ⟨6030855, false, [(3, 615273837), (4, 407676780)], 1⟩,
      ⟨8543654, false, [(4, 867322750), (5, 224852780)], 1⟩,
      ⟨12370731, false, [(5, 1074270972), (6, 68056039)], 1⟩,
      ⟨21588466, false, [(6, 1169172728), (7, 10606793)], 1⟩, ⟨49271368, true, [], 0⟩
    ]
  ]

private theorem valid104to105 : ValidRows 104 105 :=
  ValidRows.of_chunk rows104to105 rfl (by decide +kernel)

private noncomputable def rows105to106 : List (List LPEntry) :=
  [
    [
      ⟨1985383, false, [(0, 93676276), (1, 756409351)], 1⟩,
      ⟨2884590, false, [(1, 158052525), (2, 740960687)], 1⟩,
      ⟨4028017, false, [(2, 526377017), (3, 466004285)], 1⟩,
      ⟨5760169, false, [(3, 615264177), (4, 407682303)], 1⟩,
      ⟨8160764, false, [(4, 867313732), (5, 224857971)], 1⟩,
      ⟨11817719, false, [(5, 1074265372), (6, 68058631)], 1⟩,
      ⟨20629332, false, [(6, 1169170518), (7, 10607593)], 1⟩, ⟨47131283, true, [], 0⟩
    ]
  ]

private theorem valid105to106 : ValidRows 105 106 :=
  ValidRows.of_chunk rows105to106 rfl (by decide +kernel)

private noncomputable def rows106to107 : List (List LPEntry) :=
  [
    [
      ⟨1896057, false, [(0, 93674053), (1, 756409351)], 1⟩,
      ⟨2754919, false, [(1, 158047500), (2, 740962750)], 1⟩,
      ⟨3847109, false, [(2, 526370579), (3, 466007392)], 1⟩,
      ⟨5501814, false, [(3, 615254956), (4, 407687574)], 1⟩,
      ⟨7795275, false, [(4, 867305124), (5, 224862927)], 1⟩,
      ⟨11289742, false, [(5, 1074260027), (6, 68061105)], 1⟩,
      ⟨19713220, false, [(6, 1169168406), (7, 10608356)], 1⟩, ⟨45084152, true, [], 0⟩
    ]
  ]

private theorem valid106to107 : ValidRows 106 107 :=
  ValidRows.of_chunk rows106to107 rfl (by decide +kernel)

private noncomputable def rows107to108 : List (List LPEntry) :=
  [
    [
      ⟨1810815, false, [(0, 93671932), (1, 756409351)], 1⟩,
      ⟨2631170, false, [(1, 158042705), (2, 740964719)], 1⟩,
      ⟨3674451, false, [(2, 526364434), (3, 466010357)], 1⟩,
      ⟨5255215, false, [(3, 615246155), (4, 407692605)], 1⟩,
      ⟨7446380, false, [(4, 867296906), (5, 224867657)], 1⟩,
      ⟨10785647, false, [(5, 1074254922), (6, 68063467)], 1⟩,
      ⟨18838176, false, [(6, 1169166390), (7, 10609085)], 1⟩, ⟨43125938, true, [], 0⟩
    ]
  ]

private theorem valid107to108 : ValidRows 107 108 :=
  ValidRows.of_chunk rows107to108 rfl (by decide +kernel)

private noncomputable def rows108to109 : List (List LPEntry) :=
  [
    [
      ⟨1729467, false, [(0, 93669907), (1, 756409351)], 1⟩,
      ⟨2513066, false, [(1, 158038128), (2, 740966598)], 1⟩,
      ⟨3509657, false, [(2, 526358569), (3, 466013187)], 1⟩,
      ⟨5019826, false, [(3, 615237754), (4, 407697408)], 1⟩,
      ⟨7113310, false, [(4, 867289062), (5, 224872173)], 1⟩,
      ⟨10304334, false, [(5, 1074250049), (6, 68065723)], 1⟩,
      ⟨18002335, false, [(6, 1169164463), (7, 10609781)], 1⟩, ⟨41252778, true, [], 0⟩
    ]
  ]

private theorem valid108to109 : ValidRows 108 109 :=
  ValidRows.of_chunk rows108to109 rfl (by decide +kernel)

private noncomputable def rows109to110 : List (List LPEntry) :=
  [
    [
      ⟨1651830, false, [(0, 93667975), (1, 756409351)], 1⟩,
      ⟨2400343, false, [(1, 158033760), (2, 740968391)], 1⟩,
      ⟨3352361, false, [(2, 526352971), (3, 466015888)], 1⟩,
      ⟨4795126, false, [(3, 615229734), (4, 407701992)], 1⟩,
      ⟨6795332, false, [(4, 867281572), (5, 224876484)], 1⟩,
      ⟨9844756, false, [(5, 1074245395), (6, 68067877)], 1⟩,
      ⟨17203918, false, [(6, 1169162623), (7, 10610446)], 1⟩, ⟨39460978, true, [], 0⟩
    ]
  ]

private theorem valid109to110 : ValidRows 109 110 :=
  ValidRows.of_chunk rows109to110 rfl (by decide +kernel)

private noncomputable def rows110to111 : List (List LPEntry) :=
  [
    [
      ⟨1577730, false, [(0, 93666131), (1, 756409351)], 1⟩,
      ⟨2292742, false, [(1, 333480354), (2, 615342083)], 1⟩,
      ⟨3202215, false, [(2, 526347627), (3, 466018466)], 1⟩,
      ⟨4580620, false, [(3, 615222078), (4, 407706368)], 1⟩,
      ⟨6491751, false, [(4, 867274422), (5, 224880600)], 1⟩,
      ⟨9405914, false, [(5, 1074240952), (6, 68069933)], 1⟩,
      ⟨16441229, false, [(6, 1169160865), (7, 10611082)], 1⟩, ⟨37747004, true, [], 0⟩
    ]
  ]

private theorem valid110to111 : ValidRows 110 111 :=
  ValidRows.of_chunk rows110to111 rfl (by decide +kernel)

private noncomputable def rows111to112 : List (List LPEntry) :=
  [
    [
      ⟨1506999, false, [(0, 93664371), (1, 756409351)], 1⟩,
      ⟨2190027, false, [(1, 333476761), (2, 615343440)], 1⟩,
      ⟨3058886, false, [(2, 526342526), (3, 466020928)], 1⟩,
      ⟨4375837, false, [(3, 615214769), (4, 407710547)], 1⟩,
      ⟨6201902, false, [(4, 867267595), (5, 224884530)], 1⟩,
      ⟨8986857, false, [(5, 1074236709), (6, 68071897)], 1⟩,
      ⟨15712649, false, [(6, 1169159186), (7, 10611689)], 1⟩, ⟨36107476, true, [], 0⟩
    ]
  ]

private theorem valid111to112 : ValidRows 111 112 :=
  ValidRows.of_chunk rows111to112 rfl (by decide +kernel)

private noncomputable def rows112to113 : List (List LPEntry) :=
  [
    [
      ⟨1439480, false, [(0, 93662691), (1, 756409351)], 1⟩,
      ⟨2091975, false, [(1, 333473331), (2, 615344735)], 1⟩,
      ⟨2922060, false, [(2, 526337656), (3, 466023277)], 1⟩,
      ⟨4180327, false, [(3, 615207792), (4, 407714535)], 1⟩,
      ⟨5925152, false, [(4, 867261077), (5, 224888282)], 1⟩,
      ⟨8586678, false, [(5, 1074232657), (6, 68073772)], 1⟩,
      ⟨15016635, false, [(6, 1169157582), (7, 10612269)], 1⟩, ⟨34539160, true, [], 0⟩
    ]
  ]

private theorem valid112to113 : ValidRows 112 113 :=
  ValidRows.of_chunk rows112to113 rfl (by decide +kernel)

private noncomputable def rows113to114 : List (List LPEntry) :=
  [
    [
      ⟨1375027, false, [(0, 93661087), (1, 756409351)], 1⟩,
      ⟨1998373, false, [(1, 333470056), (2, 615345972)], 1⟩,
      ⟨2791435, false, [(2, 526333007), (3, 466025520)], 1⟩,
      ⟨3993661, false, [(3, 615201130), (4, 407718344)], 1⟩,
      ⟨5660899, false, [(4, 867254853), (5, 224891865)], 1⟩,
      ⟨8204514, false, [(5, 1074228787), (6, 68075563)], 1⟩,
      ⟨14351713, false, [(6, 1169156050), (7, 10612823)], 1⟩, ⟨33038964, true, [], 0⟩
    ]
  ]

private theorem valid113to114 : ValidRows 113 114 :=
  ValidRows.of_chunk rows113to114 rfl (by decide +kernel)

private noncomputable def rows114to115 : List (List LPEntry) :=
  [
    [
      ⟨1313499, false, [(0, 93659555), (1, 756409351)], 1⟩,
      ⟨1909016, false, [(1, 333466930), (2, 615347153)], 1⟩,
      ⟨2666724, false, [(2, 526328569), (3, 466027662)], 1⟩,
      ⟨3815433, false, [(3, 615194769), (4, 407721980)], 1⟩,
      ⟨5408570, false, [(4, 867248910), (5, 224895286)], 1⟩,
      ⟨7839540, false, [(5, 1074225092), (6, 68077274)], 1⟩,
      ⟨13716479, false, [(6, 1169154586), (7, 10613352)], 1⟩, ⟨31603928, true, [], 0⟩
    ]
  ]

private theorem valid114to115 : ValidRows 114 115 :=
  ValidRows.of_chunk rows114to115 rfl (by decide +kernel)

theorem cert_lp_shard4_rows : ValidRows 94 115 :=
  (ValidRows.join (ValidRows.join (ValidRows.join (ValidRows.join valid94to95 valid95to96) (ValidRows.join valid96to97 (ValidRows.join valid97to98 valid98to99))) (ValidRows.join (ValidRows.join valid99to100 valid100to101) (ValidRows.join valid101to102 (ValidRows.join valid102to103 valid103to104)))) (ValidRows.join (ValidRows.join (ValidRows.join valid104to105 valid105to106) (ValidRows.join valid106to107 (ValidRows.join valid107to108 valid108to109))) (ValidRows.join (ValidRows.join valid109to110 (ValidRows.join valid110to111 valid111to112)) (ValidRows.join valid112to113 (ValidRows.join valid113to114 valid114to115)))))

end Av1324C30aLB
