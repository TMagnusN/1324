-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.CertLPBasis

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false
set_option maxRecDepth 4096

private noncomputable def rows31to32 : List (List LPEntry) :=
  [
    [
      ⟨86561934, false, [(0, 95781094), (1, 756409351)], 1⟩,
      ⟨122789313, false, [(1, 162698896), (2, 739053014)], 1⟩,
      ⟨167470955, false, [(2, 336203397), (3, 604887365)], 1⟩,
      ⟨231540017, false, [(3, 623322304), (4, 403075836)], 1⟩,
      ⟨316556747, false, [(4, 720329259), (5, 330952794)], 1⟩,
      ⟨436653504, false, [(5, 1007232699), (6, 108180056)], 1⟩,
      ⟨694076684, false, [(6, 1124000925), (7, 32760925)], 1⟩,
      ⟨1276588326, false, [(7, 1188643956)], 557058⟩
    ]
  ]

private theorem valid31to32 : ValidRows 31 32 :=
  ValidRows.of_chunk rows31to32 rfl (by decide +kernel)

private noncomputable def rows32to33 : List (List LPEntry) :=
  [
    [
      ⟨80999929, false, [(0, 95642675), (1, 756409351)], 1⟩,
      ⟨115089655, false, [(1, 162400530), (2, 739175515)], 1⟩,
      ⟨157214369, false, [(2, 335763839), (3, 605117372)], 1⟩,
      ⟨217714000, false, [(3, 622828851), (4, 403357921)], 1⟩,
      ⟨298277109, false, [(4, 719725488), (5, 331324483)], 1⟩,
      ⟨412266306, false, [(5, 1006862372), (6, 108367188)], 1⟩,
      ⟨658145836, false, [(6, 1123778902), (7, 32858540)], 1⟩,
      ⟨1219481322, false, [(7, 1188610492)], 560177⟩
    ]
  ]

private theorem valid32to33 : ValidRows 32 33 :=
  ValidRows.of_chunk rows32to33 rfl (by decide +kernel)

private noncomputable def rows33to34 : List (List LPEntry) :=
  [
    [
      ⟨75902235, false, [(0, 95515811), (1, 756409351)], 1⟩,
      ⟨108006651, false, [(1, 162126060), (2, 739288205)], 1⟩,
      ⟨147715252, false, [(2, 531490858), (3, 463536836)], 1⟩,
      ⟨204897510, false, [(3, 622371428), (4, 403619409)], 1⟩,
      ⟨281252529, false, [(4, 719163170), (5, 331670653)], 1⟩,
      ⟨389464913, false, [(5, 1006516126), (6, 108542152)], 1⟩,
      ⟨624290867, false, [(6, 1123569706), (7, 32950516)], 1⟩,
      ⟨1165122263, false, [(7, 1188578638)], 563145⟩
    ]
  ]

private theorem valid33to34 : ValidRows 33 34 :=
  ValidRows.of_chunk rows33to34 rfl (by decide +kernel)

private noncomputable def rows34to35 : List (List LPEntry) :=
  [
    [
      ⟨71215249, false, [(0, 95399168), (1, 756409351)], 1⟩,
      ⟨101454345, false, [(1, 161872155), (2, 739392452)], 1⟩,
      ⟨138903310, false, [(2, 531177240), (3, 463688158)], 1⟩,
      ⟨192993255, false, [(3, 621946563), (4, 403862285)], 1⟩,
      ⟨265375908, false, [(4, 718638769), (5, 331993481)], 1⟩,
      ⟨368126634, false, [(5, 1006192098), (6, 108705889)], 1⟩,
      ⟨592380569, false, [(6, 1123372527), (7, 33037208)], 1⟩,
      ⟨1113356561, false, [(7, 1191258281)], 247096⟩
    ]
  ]

private theorem valid34to35 : ValidRows 34 35 :=
  ValidRows.of_chunk rows34to35 rfl (by decide +kernel)

private noncomputable def rows35to36 : List (List LPEntry) :=
  [
    [
      ⟨66882485, false, [(0, 95291341), (1, 756409351)], 1⟩,
      ⟨95379569, false, [(1, 161636754), (2, 739489101)], 1⟩,
      ⟨130724773, false, [(2, 530886165), (3, 463828603)], 1⟩,
      ⟨181917521, false, [(3, 621551268), (4, 404088257)], 1⟩,
      ⟨250552294, false, [(4, 718149149), (5, 332294898)], 1⟩,
      ⟨348140397, false, [(5, 1005888602), (6, 108859252)], 1⟩,
      ⟨562292080, false, [(6, 1123186605), (7, 33118951)], 1⟩,
      ⟨1063973824, false, [(7, 1191242256)], 248273⟩
    ]
  ]

private theorem valid35to36 : ValidRows 35 36 :=
  ValidRows.of_chunk rows35to36 rfl (by decide +kernel)

private noncomputable def rows36to37 : List (List LPEntry) :=
  [
    [
      ⟨62867180, false, [(0, 95191414), (1, 756409351)], 1⟩,
      ⟨89743289, false, [(1, 161418345), (2, 739578773)], 1⟩,
      ⟨123125291, false, [(2, 530615699), (3, 463959104)], 1⟩,
      ⟨171597406, false, [(3, 621182941), (4, 404298813)], 1⟩,
      ⟨236696941, false, [(4, 717691510), (5, 332576626)], 1⟩,
      ⟨329405353, false, [(5, 1005604105), (6, 109003013)], 1⟩,
      ⟨533908664, false, [(6, 1123011219), (7, 33196062)], 1⟩,
      ⟨1016865595, false, [(7, 1191226970)], 249396⟩
    ]
  ]

private theorem valid36to37 : ValidRows 36 37 :=
  ValidRows.of_chunk rows36to37 rfl (by decide +kernel)

private noncomputable def rows37to38 : List (List LPEntry) :=
  [
    [
      ⟨59142692, false, [(0, 95098724), (1, 756409351)], 1⟩,
      ⟨84508005, false, [(1, 161215475), (2, 739662066)], 1⟩,
      ⟨116054341, false, [(2, 530364044), (3, 464080529)], 1⟩,
      ⟨161968785, false, [(3, 620839293), (4, 404495261)], 1⟩,
      ⟨223733794, false, [(4, 717263341), (5, 332840213)], 1⟩,
      ⟨311829540, false, [(5, 1005337211), (6, 109137879)], 1⟩,
      ⟨507121891, false, [(6, 1122845699), (7, 33268835)], 1⟩,
      ⟨971928246, false, [(7, 1191212387)], 250468⟩
    ]
  ]

private theorem valid37to38 : ValidRows 37 38 :=
  ValidRows.of_chunk rows37to38 rfl (by decide +kernel)

private noncomputable def rows38to39 : List (List LPEntry) :=
  [
    [
      ⟨55684111, false, [(0, 95012652), (1, 756409351)], 1⟩,
      ⟨79638724, false, [(1, 161026788), (2, 739739536)], 1⟩,
      ⟨109466345, false, [(2, 530129576), (3, 464193660)], 1⟩,
      ⟨152974786, false, [(3, 620518296), (4, 404678761)], 1⟩,
      ⟨211594243, false, [(4, 716862375), (5, 333087053)], 1⟩,
      ⟨295328967, false, [(5, 1005086645), (6, 109264494)], 1⟩,
      ⟨481831017, false, [(6, 1122689422), (7, 33337544)], 1⟩,
      ⟨929062757, false, [(7, 1191198477)], 251490⟩
    ]
  ]

private theorem valid38to39 : ValidRows 38 39 :=
  ValidRows.of_chunk rows38to39 rfl (by decide +kernel)

private noncomputable def rows39to40 : List (List LPEntry) :=
  [
    [
      ⟨52468203, false, [(0, 94932619), (1, 756409351)], 1⟩,
      ⟨75103741, false, [(1, 160851055), (2, 739811687)], 1⟩,
      ⟨103320568, false, [(2, 529910847), (3, 464299198)], 1⟩,
      ⟨144564617, false, [(3, 620218135), (4, 404850349)], 1⟩,
      ⟨200216148, false, [(4, 716486559), (5, 333318410)], 1⟩,
      ⟨279826811, false, [(5, 1004851240), (6, 109383448)], 1⟩,
      ⟨457942411, false, [(6, 1122541810), (7, 33402444)], 1⟩,
      ⟨888174539, false, [(7, 1191185209)], 252465⟩
    ]
  ]

private theorem valid39to40 : ValidRows 39 40 :=
  ValidRows.of_chunk rows39to40 rfl (by decide +kernel)

private noncomputable def rows40to41 : List (List LPEntry) :=
  [
    [
      ⟨49473879, false, [(0, 94858101), (1, 756409351)], 1⟩,
      ⟨70874678, false, [(1, 160687177), (2, 739878971)], 1⟩,
      ⟨97580634, false, [(2, 529706563), (3, 464397766)], 1⟩,
      ⟨136692652, false, [(3, 619937183), (4, 405010956)], 1⟩,
      ⟨189543053, false, [(4, 716134030), (5, 333535431)], 1⟩,
      ⟨265252707, false, [(5, 1004629928), (6, 109495281)], 1⟩,
      ⟨435369015, false, [(6, 1122402325), (7, 33463770)], 1⟩,
      ⟨849124548, false, [(7, 1192711505)], 110629⟩
    ]
  ]

private theorem valid40to41 : ValidRows 40 41 :=
  ValidRows.of_chunk rows40to41 rfl (by decide +kernel)

private noncomputable def rows41to42 : List (List LPEntry) :=
  [
    [
      ⟨46682245, false, [(0, 94788626), (1, 756409351)], 1⟩,
      ⟨66926193, false, [(1, 160534171), (2, 739941791)], 1⟩,
      ⟨92213967, false, [(2, 529515563), (3, 464489924)], 1⟩,
      ⟨129317715, false, [(3, 619673970), (4, 405161423)], 1⟩,
      ⟨179511903, false, [(4, 871349537), (5, 222534751)], 1⟩,
      ⟨251542116, false, [(5, 1004421729), (6, 109600488)], 1⟩,
      ⟨414028547, false, [(6, 1122270459), (7, 33521747)], 1⟩,
      ⟨811828948, false, [(7, 1192704803)], 111017⟩
    ]
  ]

private theorem valid41to42 : ValidRows 41 42 :=
  ValidRows.of_chunk rows41to42 rfl (by decide +kernel)

private noncomputable def rows42to43 : List (List LPEntry) :=
  [
    [
      ⟨44076429, false, [(0, 94723777), (1, 756409351)], 1⟩,
      ⟨63235607, false, [(1, 160391159), (2, 740000508)], 1⟩,
      ⟨87191290, false, [(2, 529336805), (3, 464576175)], 1⟩,
      ⟨122398727, false, [(3, 619427031), (4, 405302587)], 1⟩,
      ⟨170063771, false, [(4, 871127007), (5, 222662851)], 1⟩,
      ⟨238635652, false, [(5, 1004225740), (6, 109699524)], 1⟩,
      ⟨393844537, false, [(6, 1122145738), (7, 33576582)], 1⟩,
      ⟨776209315, false, [(7, 1192698402)], 111388⟩
    ]
  ]

private theorem valid42to43 : ValidRows 42 43 :=
  ValidRows.of_chunk rows42to43 rfl (by decide +kernel)

private noncomputable def rows43to44 : List (List LPEntry) :=
  [
    [
      ⟨41641340, false, [(0, 94663176), (1, 756409351)], 1⟩,
      ⟨59782559, false, [(1, 160257351), (2, 740055446)], 1⟩,
      ⟨82484780, false, [(2, 529169300), (3, 464656997)], 1⟩,
      ⟨115896021, false, [(3, 619194948), (4, 405435259)], 1⟩,
      ⟨161166764, false, [(4, 870917457), (5, 222783479)], 1⟩,
      ⟨226478623, false, [(5, 1004041132), (6, 109792810)], 1⟩,
      ⟨374745929, false, [(6, 1122027725), (7, 33628468)], 1⟩,
      ⟨742190690, false, [(7, 1192692289)], 111742⟩
    ]
  ]

private theorem valid43to44 : ValidRows 43 44 :=
  ValidRows.of_chunk rows43to44 rfl (by decide +kernel)

private noncomputable def rows44to45 : List (List LPEntry) :=
  [
    [
      ⟨39363439, false, [(0, 94606487), (1, 756409351)], 1⟩,
      ⟨56547860, false, [(1, 160132005), (2, 740106909)], 1⟩,
      ⟨78067776, false, [(2, 529012098), (3, 464732848)], 1⟩,
      ⟨109779437, false, [(3, 618976646), (4, 405560052)], 1⟩,
      ⟨152788744, false, [(4, 870720131), (5, 222897070)], 1⟩,
      ⟨215020619, false, [(5, 1003867139), (6, 109880731)], 1⟩,
      ⟨356666661, false, [(6, 1121916010), (7, 33677585)], 1⟩,
      ⟨709701445, false, [(7, 1192686451)], 112081⟩
    ]
  ]

private theorem valid44to45 : ValidRows 44 45 :=
  ValidRows.of_chunk rows44to45 rfl (by decide +kernel)

private noncomputable def rows45to46 : List (List LPEntry) :=
  [
    [
      ⟨37230022, false, [(0, 94553393), (1, 756409351)], 1⟩,
      ⟨53513174, false, [(1, 160014409), (2, 740155191)], 1⟩,
      ⟨73917662, false, [(2, 528864396), (3, 464804115)], 1⟩,
      ⟨104023475, false, [(3, 618771214), (4, 405677488)], 1⟩,
      ⟨144898176, false, [(4, 870534286), (5, 223004053)], 1⟩,
      ⟨204215143, false, [(5, 1003703055), (6, 109963646)], 1⟩,
      ⟨339521108, false, [(6, 1151669630), (7, 18675455)], 1⟩,
      ⟨678658086, false, [(7, 1193546778)], 49074⟩
    ]
  ]

private theorem valid45to46 : ValidRows 45 46 :=
  ValidRows.of_chunk rows45to46 rfl (by decide +kernel)

private noncomputable def rows46to47 : List (List LPEntry) :=
  [
    [
      ⟨35228974, false, [(0, 94503594), (1, 756409351)], 1⟩,
      ⟨50662682, false, [(1, 159903951), (2, 740200542)], 1⟩,
      ⟨70015290, false, [(2, 528725510), (3, 464871128)], 1⟩,
      ⟨98605159, false, [(3, 618577834), (4, 405788035)], 1⟩,
      ⟨137464659, false, [(4, 870359204), (5, 223104839)], 1⟩,
      ⟨194017140, false, [(5, 1003548195), (6, 110041899)], 1⟩,
      ⟨323242334, false, [(6, 1151608198), (7, 18699946)], 1⟩,
      ⟨648989273, false, [(7, 1193543825)], 49209⟩
    ]
  ]

private theorem valid46to47 : ValidRows 46 47 :=
  ValidRows.of_chunk rows46to47 rfl (by decide +kernel)

private noncomputable def rows47to48 : List (List LPEntry) :=
  [
    [
      ⟨33349754, false, [(0, 94456827), (1, 756409351)], 1⟩,
      ⟨47982955, false, [(1, 159800110), (2, 740243176)], 1⟩,
      ⟨66343930, false, [(2, 528594846), (3, 464934174)], 1⟩,
      ⟨93503145, false, [(3, 618395742), (4, 405892129)], 1⟩,
      ⟨130458854, false, [(4, 870194197), (5, 223199826)], 1⟩,
      ⟨184384379, false, [(5, 1003401919), (6, 110115815)], 1⟩,
      ⟨307784032, false, [(6, 1151549862), (7, 18723202)], 1⟩,
      ⟨620634280, false, [(7, 1193541003)], 49338⟩
    ]
  ]

private theorem valid47to48 : ValidRows 47 48 :=
  ValidRows.of_chunk rows47to48 rfl (by decide +kernel)

private noncomputable def rows48to49 : List (List LPEntry) :=
  [
    [
      ⟨31583397, false, [(0, 94412868), (1, 756409351)], 1⟩,
      ⟨45462311, false, [(1, 159702434), (2, 740283279)], 1⟩,
      ⟨62888495, false, [(2, 528471867), (3, 464993512)], 1⟩,
      ⟨88697254, false, [(3, 618224219), (4, 405990181)], 1⟩,
      ⟨123852678, false, [(4, 870038603), (5, 223289394)], 1⟩,
      ⟨175278735, false, [(5, 1003263647), (6, 110185686)], 1⟩,
      ⟨293102509, false, [(6, 1151494458), (7, 18745290)], 1⟩,
      ⟨593535051, false, [(7, 1193538307)], 49461⟩
    ]
  ]

private theorem valid48to49 : ValidRows 48 49 :=
  ValidRows.of_chunk rows48to49 rfl (by decide +kernel)

private noncomputable def rows49to50 : List (List LPEntry) :=
  [
    [
      ⟨29922120, false, [(0, 94371525), (1, 756409351)], 1⟩,
      ⟨43090270, false, [(1, 159610516), (2, 740321018)], 1⟩,
      ⟨59635034, false, [(2, 528356076), (3, 465049381)], 1⟩,
      ⟨84168300, false, [(3, 618062579), (4, 406082582)], 1⟩,
      ⟨117619667, false, [(4, 869891798), (5, 223373903)], 1⟩,
      ⟨166665630, false, [(5, 1003132855), (6, 110251778)], 1⟩,
      ⟨279156533, false, [(6, 1151441829), (7, 18766271)], 1⟩,
      ⟨567636089, false, [(7, 1193535729)], 49579⟩
    ]
  ]

private theorem valid49to50 : ValidRows 49 50 :=
  ValidRows.of_chunk rows49to50 rfl (by decide +kernel)

private noncomputable def rows50to51 : List (List LPEntry) :=
  [
    [
      ⟨28358961, false, [(0, 94332623), (1, 756409351)], 1⟩,
      ⟨40857189, false, [(1, 159523983), (2, 740356547)], 1⟩,
      ⟨56570454, false, [(2, 528247007), (3, 465102008)], 1⟩,
      ⟨79898125, false, [(3, 617910176), (4, 406169704)], 1⟩,
      ⟨111735132, false, [(4, 869753201), (5, 223453686)], 1⟩,
      ⟨158513569, false, [(5, 1003009063), (6, 110314332)], 1⟩,
      ⟨265907187, false, [(6, 1151391830), (7, 18786204)], 1⟩,
      ⟨542880849, false, [(7, 1194018808)], 21695⟩
    ]
  ]

private theorem valid50to51 : ValidRows 50 51 :=
  ValidRows.of_chunk rows50to51 rfl (by decide +kernel)

private noncomputable def rows51to52 : List (List LPEntry) :=
  [
    [
      ⟨26887531, false, [(0, 94296005), (1, 756409351)], 1⟩,
      ⟨38754041, false, [(1, 159442485), (2, 740390007)], 1⟩,
      ⟨53682414, false, [(2, 528144221), (3, 465151602)], 1⟩,
      ⟨75869662, false, [(3, 617766399), (4, 406251895)], 1⟩,
      ⟨106176179, false, [(4, 869622273), (5, 223529055)], 1⟩,
      ⟨150793751, false, [(5, 1002891836), (6, 110373569)], 1⟩,
      ⟨253317683, false, [(6, 1151344320), (7, 18805145)], 1⟩,
      ⟨519212598, false, [(7, 1194017504)], 21742⟩
    ]
  ]

private theorem valid51to52 : ValidRows 51 52 :=
  ValidRows.of_chunk rows51to52 rfl (by decide +kernel)

theorem cert_lp_shard1_rows : ValidRows 31 52 :=
  (ValidRows.join (ValidRows.join (ValidRows.join (ValidRows.join valid31to32 valid32to33) (ValidRows.join valid33to34 (ValidRows.join valid34to35 valid35to36))) (ValidRows.join (ValidRows.join valid36to37 valid37to38) (ValidRows.join valid38to39 (ValidRows.join valid39to40 valid40to41)))) (ValidRows.join (ValidRows.join (ValidRows.join valid41to42 valid42to43) (ValidRows.join valid43to44 (ValidRows.join valid44to45 valid45to46))) (ValidRows.join (ValidRows.join valid46to47 (ValidRows.join valid47to48 valid48to49)) (ValidRows.join valid49to50 (ValidRows.join valid50to51 valid51to52)))))

end Av1324C30aLB
