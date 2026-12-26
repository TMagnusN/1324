-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false
set_option maxRecDepth 4096

private noncomputable def rows52to53 : List (List LPEntry) :=
  [
    [
      ⟨26096168, false, [(0, 91008581), (1, 759954802)], 1⟩,
      ⟨37606563, false, [(1, 157866250), (2, 742325523)], 1⟩,
      ⟨52118343, false, [(2, 527370470), (3, 466490262)], 1⟩,
      ⟨73711437, false, [(3, 617217208), (4, 407453587)], 1⟩,
      ⟨103231294, false, [(4, 869733212), (5, 224257782)], 1⟩,
      ⟨146776378, false, [(5, 1003424090), (6, 110747712)], 1⟩,
      ⟨246923295, false, [(6, 1152366814), (7, 18881682)], 1⟩,
      ⟨508152606, false, [(7, 1195216338)], 22450⟩
    ]
  ]

private theorem valid52to53 : DualRows 52 53 :=
  DualRows.of_chunk rows52to53 rfl (by decide +kernel)

private noncomputable def rows53to54 : List (List LPEntry) :=
  [
    [
      ⟨24770243, false, [(0, 90975483), (1, 759954802)], 1⟩,
      ⟨35710352, false, [(1, 157792577), (2, 742355744)], 1⟩,
      ⟨49510869, false, [(2, 527277374), (3, 466535166)], 1⟩,
      ⟨70066071, false, [(3, 617086669), (4, 407528198)], 1⟩,
      ⟨98187551, false, [(4, 869613985), (5, 224326409)], 1⟩,
      ⟨139740627, false, [(5, 1003316851), (6, 110801897)], 1⟩,
      ⟨235382653, false, [(6, 1152323079), (7, 18899117)], 1⟩,
      ⟨486208799, false, [(7, 1195215116)], 22495⟩
    ]
  ]

private theorem valid53to54 : DualRows 53 54 :=
  DualRows.of_chunk rows53to54 rfl (by decide +kernel)

private noncomputable def rows54to55 : List (List LPEntry) :=
  [
    [
      ⟨23519916, false, [(0, 90944272), (1, 759954802)], 1⟩,
      ⟨33921048, false, [(1, 157723056), (2, 742384262)], 1⟩,
      ⟨47048574, false, [(2, 527189462), (3, 466577570)], 1⟩,
      ⟨66619669, false, [(3, 616963255), (4, 407598737)], 1⟩,
      ⟨93412968, false, [(4, 869501120), (5, 224391373)], 1⟩,
      ⟨133066659, false, [(5, 1003215127), (6, 110853296)], 1⟩,
      ⟨224407327, false, [(6, 1152281487), (7, 18915697)], 1⟩,
      ⟨465220266, false, [(7, 1195213948)], 22538⟩
    ]
  ]

private theorem valid54to55 : DualRows 54 55 :=
  DualRows.of_chunk rows54to55 rfl (by decide +kernel)

private noncomputable def rows55to56 : List (List LPEntry) :=
  [
    [
      ⟨22340204, false, [(0, 90914824), (1, 759954802)], 1⟩,
      ⟨32231620, false, [(1, 157657417), (2, 742411188)], 1⟩,
      ⟨44721989, false, [(2, 527106395), (3, 466617637)], 1⟩,
      ⟨63359510, false, [(3, 616846510), (4, 407665464)], 1⟩,
      ⟨88890889, false, [(4, 869394224), (5, 224452902)], 1⟩,
      ⟨126733557, false, [(5, 1003118598), (6, 110902069)], 1⟩,
      ⟨213967985, false, [(6, 1152241926), (7, 18931467)], 1⟩,
      ⟨445145458, false, [(7, 1195212831)], 22579⟩
    ]
  ]

private theorem valid55to56 : DualRows 55 56 :=
  DualRows.of_chunk rows55to56 rfl (by decide +kernel)

private noncomputable def rows56to57 : List (List LPEntry) :=
  [
    [
      ⟨21226455, false, [(0, 90887023), (1, 759954802)], 1⟩,
      ⟨30635540, false, [(1, 157595404), (2, 742436626)], 1⟩,
      ⟨42522348, false, [(2, 527027861), (3, 466655518)], 1⟩,
      ⟨60273854, false, [(3, 616736014), (4, 407728620)], 1⟩,
      ⟨84605935, false, [(4, 869292932), (5, 224511206)], 1⟩,
      ⟨120721890, false, [(5, 1003026968), (6, 110948367)], 1⟩,
      ⟨204036918, false, [(6, 1152204291), (7, 18946470)], 1⟩,
      ⟨425940493, false, [(7, 1195486011)], 9893⟩
    ]
  ]

private theorem valid56to57 : DualRows 56 57 :=
  DualRows.of_chunk rows56to57 rfl (by decide +kernel)

private noncomputable def rows57to58 : List (List LPEntry) :=
  [
    [
      ⟨20174351, false, [(0, 90860760), (1, 759954802)], 1⟩,
      ⟨29126761, false, [(1, 157536783), (2, 742460672)], 1⟩,
      ⟨40441549, false, [(2, 526953569), (3, 466691352)], 1⟩,
      ⟨57351863, false, [(3, 616631379), (4, 407788425)], 1⟩,
      ⟨80543888, false, [(4, 869196910), (5, 224566475)], 1⟩,
      ⟨115013572, false, [(5, 1002939962), (6, 110992329)], 1⟩,
      ⟨194587883, false, [(6, 1152168482), (7, 18960745)], 1⟩,
      ⟨407567441, false, [(7, 1195485444)], 9909⟩
    ]
  ]

private theorem valid57to58 : DualRows 57 58 :=
  DualRows.of_chunk rows57to58 rfl (by decide +kernel)

private noncomputable def rows58to59 : List (List LPEntry) :=
  [
    [
      ⟨19179889, false, [(0, 90835936), (1, 759954802)], 1⟩,
      ⟨27699692, false, [(1, 157481337), (2, 742483417)], 1⟩,
      ⟨38472110, false, [(2, 526883253), (3, 466725268)], 1⟩,
      ⟨54583529, false, [(3, 616532247), (4, 407845086)], 1⟩,
      ⟨76691582, false, [(4, 869105847), (5, 224618891)], 1⟩,
      ⟨109591727, false, [(5, 1002857322), (6, 111034085)], 1⟩,
      ⟨185596083, false, [(6, 1152134407), (7, 18974329)], 1⟩,
      ⟨389990287, false, [(7, 1195484902)], 9925⟩
    ]
  ]

private theorem valid58to59 : DualRows 58 59 :=
  DualRows.of_chunk rows58to59 rfl (by decide +kernel)

private noncomputable def rows59to60 : List (List LPEntry) :=
  [
    [
      ⟨18239371, false, [(0, 90812459), (1, 759954802)], 1⟩,
      ⟨26349172, false, [(1, 157428865), (2, 742504941)], 1⟩,
      ⟨36607125, false, [(2, 526816667), (3, 466757386)], 1⟩,
      ⟨51959596, false, [(3, 616438285), (4, 407898791)], 1⟩,
      ⟨73036804, false, [(4, 869019453), (5, 224668619)], 1⟩,
      ⟨104440584, false, [(5, 1002778809), (6, 111073756)], 1⟩,
      ⟨177038083, false, [(6, 1152101975), (7, 18987257)], 1⟩,
      ⟨373174566, false, [(7, 1195484384)], 9940⟩
    ]
  ]

private theorem valid59to60 : DualRows 59 60 :=
  DualRows.of_chunk rows59to60 rfl (by decide +kernel)

private noncomputable def rows60to61 : List (List LPEntry) :=
  [
    [
      ⟨17349381, false, [(0, 90790243), (1, 759954802)], 1⟩,
      ⟨25070437, false, [(1, 157379182), (2, 742525321)], 1⟩,
      ⟨34840210, false, [(2, 526753582), (3, 466787814)], 1⟩,
      ⟨49471495, false, [(3, 616349187), (4, 407949716)], 1⟩,
      ⟨69568205, false, [(4, 868937459), (5, 224715814)], 1⟩,
      ⟨99541038, false, [(5, 1075948135), (6, 67871772)], 1⟩,
      ⟨168891735, false, [(6, 1152071104), (7, 18999564)], 1⟩,
      ⟨357087304, false, [(7, 1195483888)], 9954⟩
    ]
  ]

private theorem valid60to61 : DualRows 60 61 :=
  DualRows.of_chunk rows60to61 rfl (by decide +kernel)

private noncomputable def rows61to62 : List (List LPEntry) :=
  [
    [
      ⟨16506767, false, [(0, 90769209), (1, 759954802)], 1⟩,
      ⟨23859083, false, [(1, 157332117), (2, 742544628)], 1⟩,
      ⟨33165462, false, [(2, 526693788), (3, 466816656)], 1⟩,
      ⟨47111280, false, [(3, 616264669), (4, 407998024)], 1⟩,
      ⟨66274441, false, [(4, 868859599), (5, 224760630)], 1⟩,
      ⟨94879161, false, [(5, 1075900746), (6, 67893703)], 1⟩,
      ⟨161136100, false, [(6, 1152041713), (7, 19011280)], 1⟩,
      ⟨341695822, false, [(7, 1195636474)], 4360⟩
    ]
  ]

private theorem valid61to62 : DualRows 61 62 :=
  DualRows.of_chunk rows61to62 rfl (by decide +kernel)

private noncomputable def rows62to63 : List (List LPEntry) :=
  [
    [
      ⟨15708616, false, [(0, 90749286), (1, 759954802)], 1⟩,
      ⟨22711041, false, [(1, 157287512), (2, 742562925)], 1⟩,
      ⟨31577413, false, [(2, 526637089), (3, 466844004)], 1⟩,
      ⟨44871315, false, [(3, 616184457), (4, 408043870)], 1⟩,
      ⟨63145102, false, [(4, 868785626), (5, 224803209)], 1⟩,
      ⟨90443262, false, [(5, 1075855654), (6, 67914571)], 1⟩,
      ⟨153751360, false, [(6, 1152013727), (7, 19022436)], 1⟩,
      ⟨326969240, false, [(7, 1195636222)], 4366⟩
    ]
  ]

private theorem valid62to63 : DualRows 62 63 :=
  DualRows.of_chunk rows62to63 rfl (by decide +kernel)

private noncomputable def rows63to64 : List (List LPEntry) :=
  [
    [
      ⟨14952235, false, [(0, 90730405), (1, 759954802)], 1⟩,
      ⟨21622541, false, [(1, 157245221), (2, 742580273)], 1⟩,
      ⟨30070896, false, [(2, 526583301), (3, 466869948)], 1⟩,
      ⟨42744424, false, [(3, 616108294), (4, 408087402)], 1⟩,
      ⟨60170833, false, [(4, 868715318), (5, 224843678)], 1⟩,
      ⟨86222185, false, [(5, 1075812745), (6, 67934428)], 1⟩,
      ⟨146718761, false, [(6, 1151987076), (7, 19033060)], 1⟩,
      ⟨312878835, false, [(7, 1195635982)], 4371⟩
    ]
  ]

private theorem valid63to64 : DualRows 63 64 :=
  DualRows.of_chunk rows63to64 rfl (by decide +kernel)

private noncomputable def rows64to65 : List (List LPEntry) :=
  [
    [
      ⟨14235134, false, [(0, 90712505), (1, 759954802)], 1⟩,
      ⟨20590033, false, [(1, 157205104), (2, 742596729)], 1⟩,
      ⟨28641046, false, [(2, 526532251), (3, 466894572)], 1⟩,
      ⟨40724002, false, [(3, 616035944), (4, 408128755)], 1⟩,
      ⟨57343111, false, [(4, 868648474), (5, 224882153)], 1⟩,
      ⟨82205292, false, [(5, 1075771912), (6, 67953325)], 1⟩,
      ⟨140020565, false, [(6, 1151961693), (7, 19043179)], 1⟩,
      ⟨299397139, false, [(7, 1195635752)], 4377⟩
    ]
  ]

private theorem valid64to65 : DualRows 64 65 :=
  DualRows.of_chunk rows64to65 rfl (by decide +kernel)

private noncomputable def rows65to66 : List (List LPEntry) :=
  [
    [
      ⟨13554967, false, [(0, 90695526), (1, 759954802)], 1⟩,
      ⟨19610173, false, [(1, 157167034), (2, 742612346)], 1⟩,
      ⟨27283336, false, [(2, 526483776), (3, 466917954)], 1⟩,
      ⟨38804000, false, [(3, 615967189), (4, 408168052)], 1⟩,
      ⟨54654086, false, [(4, 868584909), (5, 224918740)], 1⟩,
      ⟨78382451, false, [(5, 1075733052), (6, 67971309)], 1⟩,
      ⟨133639990, false, [(6, 1151937513), (7, 19052818)], 1⟩,
      ⟨286497855, false, [(7, 1195635531)], 4382⟩
    ]
  ]

private theorem valid65to66 : DualRows 65 66 :=
  DualRows.of_chunk rows65to66 rfl (by decide +kernel)

private noncomputable def rows66to67 : List (List LPEntry) :=
  [
    [
      ⟨12909526, false, [(0, 90679415), (1, 759954802)], 1⟩,
      ⟨18679844, false, [(1, 157130887), (2, 742627174)], 1⟩,
      ⟨25993593, false, [(2, 526437728), (3, 466940165)], 1⟩,
      ⟨36978865, false, [(3, 615901832), (4, 408205408)], 1⟩,
      ⟨52096468, false, [(4, 868524450), (5, 224953540)], 1⟩,
      ⟨74744016, false, [(5, 1075696066), (6, 67988425)], 1⟩,
      ⟨127561155, false, [(6, 1151914476), (7, 19062001)], 1⟩,
      ⟨274155634, false, [(7, 1195720613)], 1919⟩
    ]
  ]

private theorem valid66to67 : DualRows 66 67 :=
  DualRows.of_chunk rows66to67 rfl (by decide +kernel)

private noncomputable def rows67to68 : List (List LPEntry) :=
  [
    [
      ⟨12296753, false, [(0, 90664119), (1, 759954802)], 1⟩,
      ⟨17796170, false, [(1, 157096554), (2, 742641257)], 1⟩,
      ⟨24767977, false, [(2, 526393969), (3, 466961272)], 1⟩,
      ⟨35243471, false, [(3, 615839689), (4, 408240927)], 1⟩,
      ⟨49663447, false, [(4, 868466937), (5, 224986645)], 1⟩,
      ⟨71280811, false, [(5, 1075660862), (6, 68004717)], 1⟩,
      ⟨121769025, false, [(6, 1151892526), (7, 19070751)], 1⟩,
      ⟨262345764, false, [(7, 1195720501)], 1921⟩
    ]
  ]

private theorem valid67to68 : DualRows 67 68 :=
  DualRows.of_chunk rows67to68 rfl (by decide +kernel)

private noncomputable def rows68to69 : List (List LPEntry) :=
  [
    [
      ⟨11714747, false, [(0, 90649591), (1, 759954802)], 1⟩,
      ⟨16956504, false, [(1, 157063930), (2, 742654640)], 1⟩,
      ⟨23602950, false, [(2, 526352374), (3, 466981335)], 1⟩,
      ⟨33593059, false, [(3, 615780588), (4, 408274707)], 1⟩,
      ⟨47348628, false, [(4, 868412218), (5, 225018141)], 1⟩,
      ⟨67984109, false, [(5, 1075627350), (6, 68020226)], 1⟩,
      ⟨116249355, false, [(6, 1151871609), (7, 19079090)], 1⟩,
      ⟨251045286, false, [(7, 1195720394)], 1923⟩
    ]
  ]

private theorem valid68to69 : DualRows 68 69 :=
  DualRows.of_chunk rows68to69 rfl (by decide +kernel)

private noncomputable def rows69to70 : List (List LPEntry) :=
  [
    [
      ⟨11161756, false, [(0, 90635787), (1, 759954802)], 1⟩,
      ⟨16158406, false, [(1, 157032922), (2, 742667360)], 1⟩,
      ⟨22495239, false, [(2, 526312825), (3, 467000411)], 1⟩,
      ⟨32023190, false, [(3, 615724372), (4, 408306838)], 1⟩,
      ⟨45145990, false, [(4, 868360150), (5, 225048111)], 1⟩,
      ⟨64845618, false, [(5, 1075595446), (6, 68034991)], 1⟩,
      ⟨110988658, false, [(6, 1151851673), (7, 19087037)], 1⟩,
      ⟨240232232, false, [(7, 1195720292)], 1925⟩
    ]
  ]

private theorem valid69to70 : DualRows 69 70 :=
  DualRows.of_chunk rows69to70 rfl (by decide +kernel)

private noncomputable def rows70to71 : List (List LPEntry) :=
  [
    [
      ⟨10636168, false, [(0, 90622667), (1, 759954802)], 1⟩,
      ⟨15399622, false, [(1, 157003440), (2, 742679453)], 1⟩,
      ⟨21441802, false, [(2, 526275214), (3, 467018553)], 1⟩,
      ⟨30529704, false, [(3, 615670891), (4, 408337406)], 1⟩,
      ⟨43049848, false, [(4, 868310600), (5, 225076631)], 1⟩,
      ⟨61857457, false, [(5, 1075565071), (6, 68049048)], 1⟩,
      ⟨105974160, false, [(6, 1151832670), (7, 19094613)], 1⟩,
      ⟨229885572, false, [(7, 1195720194)], 1926⟩
    ]
  ]

private theorem valid70to71 : DualRows 70 71 :=
  DualRows.of_chunk rows70to71 rfl (by decide +kernel)

private noncomputable def rows71to72 : List (List LPEntry) :=
  [
    [
      ⟨10136493, false, [(0, 90610194), (1, 759954802)], 1⟩,
      ⟨14678057, false, [(1, 156975405), (2, 742690953)], 1⟩,
      ⟨20439799, false, [(2, 526239439), (3, 467035809)], 1⟩,
      ⟨29108688, false, [(3, 615620005), (4, 408366490)], 1⟩,
      ⟨41054828, false, [(4, 868263440), (5, 225103776)], 1⟩,
      ⟨59012143, false, [(5, 1075536147), (6, 68062433)], 1⟩,
      ⟨101193760, false, [(6, 1151814554), (7, 19101834)], 1⟩,
      ⟨219985199, false, [(7, 1195720100)], 1928⟩
    ]
  ]

private theorem valid71to72 : DualRows 71 72 :=
  DualRows.of_chunk rows71to72 rfl (by decide +kernel)

private noncomputable def rows72to73 : List (List LPEntry) :=
  [
    [
      ⟨9661347, false, [(0, 90598333), (1, 759954802)], 1⟩,
      ⟨13991757, false, [(1, 156948740), (2, 742701892)], 1⟩,
      ⟨19486568, false, [(2, 526205405), (3, 467052225)], 1⟩,
      ⟨27756455, false, [(3, 615571582), (4, 408394167)], 1⟩,
      ⟨39155842, false, [(4, 868218551), (5, 225129615)], 1⟩,
      ⟨56302569, false, [(5, 1075508604), (6, 68075180)], 1⟩,
      ⟨96635991, false, [(6, 1151797281), (7, 19108720)], 1⟩, ⟨210511539, false, [(7, 1195767521)], 844⟩
    ]
  ]

private theorem valid72to73 : DualRows 72 73 :=
  DualRows.of_chunk rows72to73 rfl (by decide +kernel)

theorem cert_lp_shard2_rows : DualRows 52 73 :=
  (DualRows.join (DualRows.join (DualRows.join (DualRows.join valid52to53 valid53to54) (DualRows.join valid54to55 (DualRows.join valid55to56 valid56to57))) (DualRows.join (DualRows.join valid57to58 valid58to59) (DualRows.join valid59to60 (DualRows.join valid60to61 valid61to62)))) (DualRows.join (DualRows.join (DualRows.join valid62to63 valid63to64) (DualRows.join valid64to65 (DualRows.join valid65to66 valid66to67))) (DualRows.join (DualRows.join valid67to68 (DualRows.join valid68to69 valid69to70)) (DualRows.join valid70to71 (DualRows.join valid71to72 valid72to73)))))

end Av1324C30aLB
