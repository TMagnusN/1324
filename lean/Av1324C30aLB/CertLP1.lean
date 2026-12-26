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
      ⟨87819598, false, [(0, 92549326), (1, 759954802)], 1⟩,
      ⟨124505933, false, [(1, 161242566), (2, 740940535)], 1⟩,
      ⟨169827428, false, [(2, 335217130), (3, 606417088)], 1⟩,
      ⟨234818923, false, [(3, 622986388), (4, 404156133)], 1⟩,
      ⟨321072499, false, [(4, 720297407), (5, 331810975)], 1⟩,
      ⟨442920693, false, [(5, 1007937916), (6, 108466998)], 1⟩,
      ⟨704152559, false, [(6, 1125027845), (7, 32842588)], 1⟩,
      ⟨1295390361, false, [(7, 1189809039)], 569461⟩
    ]
  ]

private theorem valid31to32 : DualRows 31 32 :=
  DualRows.of_chunk rows31to32 rfl (by decide +kernel)

private noncomputable def rows32to33 : List (List LPEntry) :=
  [
    [
      ⟨82212336, false, [(0, 92409357), (1, 759954802)], 1⟩,
      ⟨116748347, false, [(1, 160941159), (2, 741064174)], 1⟩,
      ⟨159493510, false, [(2, 334772938), (3, 606649443)], 1⟩,
      ⟨220888473, false, [(3, 622487545), (4, 404441253)], 1⟩,
      ⟨302655081, false, [(4, 719686991), (5, 332186719)], 1⟩,
      ⟨418351918, false, [(5, 1007563440), (6, 108656211)], 1⟩,
      ⟨667966628, false, [(6, 1124803351), (7, 32941284)], 1⟩,
      ⟨1237935476, false, [(7, 1189775061)], 572677⟩
    ]
  ]

private theorem valid32to33 : DualRows 32 33 :=
  DualRows.of_chunk rows32to33 rfl (by decide +kernel)

private noncomputable def rows33to34 : List (List LPEntry) :=
  [
    [
      ⟨77071474, false, [(0, 92281030), (1, 759954802)], 1⟩,
      ⟨109609504, false, [(1, 160663792), (2, 741177952)], 1⟩,
      ⟨149916987, false, [(2, 530862213), (3, 464806038)], 1⟩,
      ⟨207970591, false, [(3, 622024962), (4, 404705649)], 1⟩,
      ⟨285496382, false, [(4, 719118293), (5, 332536783)], 1⟩,
      ⟨395373154, false, [(5, 1007213198), (6, 108833179)], 1⟩,
      ⟨633859581, false, [(6, 1124591753), (7, 33034309)], 1⟩,
      ⟨1183224620, false, [(7, 1189742705)], 575739⟩
    ]
  ]

private theorem valid33to34 : DualRows 33 34 :=
  DualRows.of_chunk rows33to34 rfl (by decide +kernel)

private noncomputable def rows34to35 : List (List LPEntry) :=
  [
    [
      ⟨72343080, false, [(0, 92163000), (1, 759954802)], 1⟩,
      ⟨103001729, false, [(1, 160407059), (2, 741283265)], 1⟩,
      ⟨141031203, false, [(2, 530544961), (3, 464959063)], 1⟩,
      ⟨195967975, false, [(3, 621595155), (4, 404951311)], 1⟩,
      ⟨269489313, false, [(4, 718587763), (5, 332863351)], 1⟩,
      ⟨373861735, false, [(5, 1006885321), (6, 108998846)], 1⟩,
      ⟨601700611, false, [(6, 1124392242), (7, 33122021)], 1⟩,
      ⟨1131107036, false, [(7, 1192439720)], 253084⟩
    ]
  ]

private theorem valid34to35 : DualRows 34 35 :=
  DualRows.of_chunk rows34to35 rfl (by decide +kernel)

private noncomputable def rows35to36 : List (List LPEntry) :=
  [
    [
      ⟨67969521, false, [(0, 92053827), (1, 759954802)], 1⟩,
      ⟨96873817, false, [(1, 160168971), (2, 741380931)], 1⟩,
      ⟨132781715, false, [(2, 530250426), (3, 465101131)], 1⟩,
      ⟨184796883, false, [(3, 621195123), (4, 405179955)], 1⟩,
      ⟨254538899, false, [(4, 718092256), (5, 333168362)], 1⟩,
      ⟨353706598, false, [(5, 1006578117), (6, 109154068)], 1⟩,
      ⟨571367259, false, [(6, 1124204056), (7, 33204754)], 1⟩,
      ⟨1081369279, false, [(7, 1192423428)], 254301⟩
    ]
  ]

private theorem valid35to36 : DualRows 35 36 :=
  DualRows.of_chunk rows35to36 rfl (by decide +kernel)

private noncomputable def rows36to37 : List (List LPEntry) :=
  [
    [
      ⟨63915156, false, [(0, 91952621), (1, 759954802)], 1⟩,
      ⟨91186584, false, [(1, 159948004), (2, 741471573)], 1⟩,
      ⟨125113844, false, [(2, 529976657), (3, 465233182)], 1⟩,
      ⟨174384369, false, [(3, 620822256), (4, 405393072)], 1⟩,
      ⟨240560349, false, [(4, 717628959), (5, 333453545)], 1⟩,
      ⟨334806900, false, [(5, 1006290048), (6, 109299621)], 1⟩,
      ⟨542743016, false, [(6, 1124026474), (7, 33282825)], 1⟩,
      ⟨1033903952, false, [(7, 1192407880)], 255463⟩
    ]
  ]

private theorem valid36to37 : DualRows 36 37 :=
  DualRows.of_chunk rows36to37 rfl (by decide +kernel)

private noncomputable def rows37to38 : List (List LPEntry) :=
  [
    [
      ⟨60153334, false, [(0, 91858718), (1, 759954802)], 1⟩,
      ⟨85902297, false, [(1, 159742692), (2, 741555793)], 1⟩,
      ⟨117976890, false, [(2, 529721844), (3, 465356090)], 1⟩,
      ⟨164666249, false, [(3, 620474255), (4, 405591977)], 1⟩,
      ⟨227477556, false, [(4, 717195351), (5, 333720454)], 1⟩,
      ⟨317070662, false, [(5, 1006019712), (6, 109436215)], 1⟩,
      ⟨515719639, false, [(6, 1123858823), (7, 33356530)], 1⟩,
      ⟨988608387, false, [(7, 1192393043)], 256572⟩
    ]
  ]

private theorem valid37to38 : DualRows 37 38 :=
  DualRows.of_chunk rows37to38 rfl (by decide +kernel)

private noncomputable def rows38to39 : List (List LPEntry) :=
  [
    [
      ⟨56658976, false, [(0, 91771492), (1, 759954802)], 1⟩,
      ⟨80985813, false, [(1, 159551671), (2, 741634151)], 1⟩,
      ⟨111325158, false, [(2, 529484354), (3, 465470641)], 1⟩,
      ⟨155585586, false, [(3, 620149081), (4, 405777835)], 1⟩,
      ⟨215221850, false, [(4, 716789155), (5, 333970489)], 1⟩,
      ⟨300413862, false, [(5, 1005765830), (6, 109564495)], 1⟩,
      ⟨490196533, false, [(6, 1123700480), (7, 33426143)], 1⟩,
      ⟨945384447, false, [(7, 1192378884)], 257630⟩
    ]
  ]

private theorem valid38to39 : DualRows 38 39 :=
  DualRows.of_chunk rows38to39 rfl (by decide +kernel)

private noncomputable def rows39to40 : List (List LPEntry) :=
  [
    [
      ⟨53408722, false, [(0, 91690359), (1, 759954802)], 1⟩,
      ⟨76405327, false, [(1, 159373705), (2, 741707154)], 1⟩,
      ⟨105117827, false, [(2, 529262731), (3, 465577540)], 1⟩,
      ⟨147091516, false, [(3, 619844912), (4, 405951686)], 1⟩,
      ⟨203731023, false, [(4, 716408309), (5, 334204919)], 1⟩,
      ⟨284759634, false, [(5, 1005527228), (6, 109685053)], 1⟩,
      ⟨466080182, false, [(6, 1123550864), (7, 33491919)], 1⟩,
      ⟨904138338, false, [(7, 1192365374)], 258639⟩
    ]
  ]

private theorem valid39to40 : DualRows 39 40 :=
  DualRows.of_chunk rows39to40 rfl (by decide +kernel)

private noncomputable def rows40to41 : List (List LPEntry) :=
  [
    [
      ⟨50381392, false, [(0, 91614790), (1, 759954802)], 1⟩,
      ⟨72132386, false, [(1, 159207688), (2, 741775256)], 1⟩,
      ⟨99318442, false, [(2, 529055674), (3, 465677413)], 1⟩,
      ⟨139138340, false, [(3, 619560113), (4, 406114467)], 1⟩,
      ⟨192948544, false, [(4, 716050941), (5, 334424898)], 1⟩,
      ⟨270037561, false, [(5, 1005302835), (6, 109798433)], 1⟩,
      ⟨443283619, false, [(6, 1123409436), (7, 33554095)], 1⟩,
      ⟨864732934, false, [(7, 1193902295)], 113542⟩
    ]
  ]

private theorem valid40to41 : DualRows 40 41 :=
  DualRows.of_chunk rows40to41 rfl (by decide +kernel)

private noncomputable def rows41to42 : List (List LPEntry) :=
  [
    [
      ⟨47558022, false, [(0, 91544313), (1, 759954802)], 1⟩,
      ⟨68141581, false, [(1, 159052632), (2, 741838861)], 1⟩,
      ⟨93894357, false, [(2, 528862015), (3, 465770823)], 1⟩,
      ⟨131684804, false, [(3, 619293206), (4, 406267022)], 1⟩,
      ⟨182809349, false, [(4, 871614335), (5, 223175016)], 1⟩,
      ⟨256183042, false, [(5, 1005091664), (6, 109905132)], 1⟩,
      ⟨421724656, false, [(6, 1123275686), (7, 33612896)], 1⟩,
      ⟨827083049, false, [(7, 1193895464)], 113945⟩
    ]
  ]

private theorem valid41to42 : DualRows 41 42 :=
  DualRows.of_chunk rows41to42 rfl (by decide +kernel)

private noncomputable def rows42to43 : List (List LPEntry) :=
  [
    [
      ⟨44921683, false, [(0, 91478505), (1, 759954802)], 1⟩,
      ⟨64410177, false, [(1, 158907656), (2, 741898331)], 1⟩,
      ⟨88816225, false, [(2, 528680709), (3, 465858275)], 1⟩,
      ⟨124689115, false, [(3, 619042693), (4, 406410206)], 1⟩,
      ⟨173256505, false, [(4, 871388518), (5, 223304995)], 1⟩,
      ⟨243136626, false, [(5, 1004892811), (6, 110005607)], 1⟩,
      ⟨401326840, false, [(6, 1123149140), (7, 33668530)], 1⟩,
      ⟨791110876, false, [(7, 1193888937)], 114330⟩
    ]
  ]

private theorem valid42to43 : DualRows 42 43 :=
  DualRows.of_chunk rows42to43 rfl (by decide +kernel)

private noncomputable def rows43to44 : List (List LPEntry) :=
  [
    [
      ⟨42457231, false, [(0, 91416987), (1, 759954802)], 1⟩,
      ⟨60917755, false, [(1, 158771964), (2, 741953993)], 1⟩,
      ⟨84055914, false, [(2, 528510750), (3, 465940254)], 1⟩,
      ⟨118111882, false, [(3, 618807166), (4, 406544825)], 1⟩,
      ⟨164258052, false, [(4, 871175806), (5, 223427431)], 1⟩,
      ⟨230843549, false, [(5, 1004705440), (6, 110100281)], 1⟩,
      ⟨382019118, false, [(6, 1123029357), (7, 33721191)], 1⟩,
      ⟨756742024, false, [(7, 1193882702)], 114698⟩
    ]
  ]

private theorem valid43to44 : DualRows 43 44 :=
  DualRows.of_chunk rows43to44 rfl (by decide +kernel)

private noncomputable def rows44to45 : List (List LPEntry) :=
  [
    [
      ⟨40151076, false, [(0, 91359420), (1, 759954802)], 1⟩,
      ⟨57644929, false, [(1, 158644804), (2, 742006155)], 1⟩,
      ⟨79586722, false, [(2, 528351184), (3, 466017220)], 1⟩,
      ⟨111923058, false, [(3, 618585547), (4, 406671494)], 1⟩,
      ⟨155781774, false, [(4, 870975438), (5, 223542762)], 1⟩,
      ⟨219253322, false, [(5, 1004528782), (6, 110189541)], 1⟩,
      ⟨363735417, false, [(6, 1122915926), (7, 33771059)], 1⟩,
      ⟨723905369, false, [(7, 1193876744)], 115050⟩
    ]
  ]

private theorem valid44to45 : DualRows 44 45 :=
  DualRows.of_chunk rows44to45 rfl (by decide +kernel)

private noncomputable def rows45to46 : List (List LPEntry) :=
  [
    [
      ⟨37990377, false, [(0, 91305485), (1, 759954802)], 1⟩,
      ⟨54573302, false, [(1, 158525462), (2, 742055110)], 1⟩,
      ⟨75386055, false, [(2, 528201206), (3, 466089561)], 1⟩,
      ⟨106097169, false, [(3, 618376925), (4, 406790735)], 1⟩,
      ⟨147796051, false, [(4, 870786666), (5, 223651418)], 1⟩,
      ⟨208319365, false, [(5, 1004362127), (6, 110273748)], 1⟩,
      ⟨346387893, false, [(6, 1152743747), (7, 18731422)], 1⟩,
      ⟨692518750, false, [(7, 1194743413)], 50466⟩
    ]
  ]

private theorem valid45to46 : DualRows 45 46 :=
  DualRows.of_chunk rows45to46 rfl (by decide +kernel)

private noncomputable def rows46to47 : List (List LPEntry) :=
  [
    [
      ⟨35962958, false, [(0, 91254876), (1, 759954802)], 1⟩,
      ⟨51687059, false, [(1, 158413322), (2, 742101110)], 1⟩,
      ⟨71434777, false, [(2, 528060132), (3, 466157607)], 1⟩,
      ⟨100611216, false, [(3, 618180476), (4, 406903018)], 1⟩,
      ⟨140270394, false, [(4, 870608769), (5, 223753815)], 1⟩,
      ⟨197996339, false, [(5, 1004204784), (6, 110353249)], 1⟩,
      ⟨329911249, false, [(6, 1152681307), (7, 18756313)], 1⟩,
      ⟨662509930, false, [(7, 1194740397)], 50606⟩
    ]
  ]

private theorem valid46to47 : DualRows 46 47 :=
  DualRows.of_chunk rows46to47 rfl (by decide +kernel)

private noncomputable def rows47to48 : List (List LPEntry) :=
  [
    [
      ⟨34058272, false, [(0, 91207331), (1, 759954802)], 1⟩,
      ⟨48972773, false, [(1, 158307864), (2, 742144370)], 1⟩,
      ⟨67716151, false, [(2, 527927365), (3, 466221647)], 1⟩,
      ⟨95443806, false, [(3, 617995433), (4, 407008782)], 1⟩,
      ⟨133175337, false, [(4, 870441052), (5, 223850352)], 1⟩,
      ⟨188241910, false, [(5, 1004056107), (6, 110428371)], 1⟩,
      ⟨314259239, false, [(6, 1152621992), (7, 18779959)], 1⟩,
      ⟨633818579, false, [(7, 1194737514)], 50741⟩
    ]
  ]

private theorem valid47to48 : DualRows 47 48 :=
  DualRows.of_chunk rows47to48 rfl (by decide +kernel)

private noncomputable def rows48to49 : List (List LPEntry) :=
  [
    [
      ⟨32267346, false, [(0, 91162626), (1, 759954802)], 1⟩,
      ⟨46418756, false, [(1, 158208632), (2, 742185075)], 1⟩,
      ⟨64215063, false, [(2, 527802364), (3, 466281940)], 1⟩,
      ⟨90574684, false, [(3, 617821072), (4, 407108440)], 1⟩,
      ⟨126482675, false, [(4, 870282846), (5, 223941415)], 1⟩,
      ⟨179017863, false, [(5, 1003915514), (6, 110499409)], 1⟩,
      ⟨299388212, false, [(6, 1152565636), (7, 18802424)], 1⟩,
      ⟨606386976, false, [(7, 1194734757)], 50869⟩
    ]
  ]

private theorem valid48to49 : DualRows 48 49 :=
  DualRows.of_chunk rows48to49 rfl (by decide +kernel)

private noncomputable def rows49to50 : List (List LPEntry) :=
  [
    [
      ⟨30582386, false, [(0, 91120566), (1, 759954802)], 1⟩,
      ⟨44014508, false, [(1, 158115219), (2, 742223394)], 1⟩,
      ⟨60917516, false, [(2, 527684630), (3, 466338728)], 1⟩,
      ⟨85984579, false, [(3, 617656703), (4, 407202388)], 1⟩,
      ⟨120165835, false, [(4, 870133524), (5, 224027364)], 1⟩,
      ⟨170289539, false, [(5, 1003782477), (6, 110566629)], 1⟩,
      ⟨285256963, false, [(6, 1152512084), (7, 18823772)], 1⟩,
      ⟨580159934, false, [(7, 1194732121)], 50992⟩
    ]
  ]

private theorem valid49to50 : DualRows 49 50 :=
  DualRows.of_chunk rows49to50 rfl (by decide +kernel)

private noncomputable def rows50to51 : List (List LPEntry) :=
  [
    [
      ⟨28996413, false, [(0, 91080977), (1, 759954802)], 1⟩,
      ⟨41750350, false, [(1, 158027250), (2, 742259480)], 1⟩,
      ⟨57810361, false, [(2, 527573694), (3, 466392238)], 1⟩,
      ⟨81655247, false, [(3, 617501672), (4, 407290998)], 1⟩,
      ⟨114200024, false, [(4, 869992500), (5, 224108537)], 1⟩,
      ⟨162025370, false, [(5, 1003656515), (6, 110630274)], 1⟩,
      ⟨271826589, false, [(6, 1152461188), (7, 18844061)], 1⟩,
      ⟨555081741, false, [(7, 1195218950)], 22354⟩
    ]
  ]

private theorem valid50to51 : DualRows 50 51 :=
  DualRows.of_chunk rows50to51 rfl (by decide +kernel)

private noncomputable def rows51to52 : List (List LPEntry) :=
  [
    [
      ⟨27503008, false, [(0, 91043698), (1, 759954802)], 1⟩,
      ⟨39617216, false, [(1, 157944371), (2, 742293477)], 1⟩,
      ⟨54881195, false, [(2, 527469113), (3, 466442682)], 1⟩,
      ⟨77569537, false, [(3, 617355364), (4, 407374622)], 1⟩,
      ⟨108562256, false, [(4, 869859229), (5, 224185247)], 1⟩,
      ⟨154196485, false, [(5, 1003537187), (6, 110690567)], 1⟩,
      ⟨259060311, false, [(6, 1152412808), (7, 18863347)], 1⟩,
      ⟨531095119, false, [(7, 1195217615)], 22403⟩
    ]
  ]

private theorem valid51to52 : DualRows 51 52 :=
  DualRows.of_chunk rows51to52 rfl (by decide +kernel)

theorem cert_lp_shard1_rows : DualRows 31 52 :=
  (DualRows.join (DualRows.join (DualRows.join (DualRows.join valid31to32 valid32to33) (DualRows.join valid33to34 (DualRows.join valid34to35 valid35to36))) (DualRows.join (DualRows.join valid36to37 valid37to38) (DualRows.join valid38to39 (DualRows.join valid39to40 valid40to41)))) (DualRows.join (DualRows.join (DualRows.join valid41to42 valid42to43) (DualRows.join valid43to44 (DualRows.join valid44to45 valid45to46))) (DualRows.join (DualRows.join valid46to47 (DualRows.join valid47to48 valid48to49)) (DualRows.join valid49to50 (DualRows.join valid50to51 valid51to52)))))

end Av1324C30aLB
