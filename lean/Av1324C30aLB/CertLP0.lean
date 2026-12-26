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
      ⟨757614767, false, [(1, 717147582), (2, 104185062)], 1⟩, ⟨931433394, false, [(2, 878119741)], 1⟩,
      ⟨1122144510, false, [(2, 148102561), (3, 763799532)], 1⟩,
      ⟨1365697969, false, [(3, 193742716), (4, 749004076)], 1⟩,
      ⟨1647124532, false, [(4, 286064603), (5, 685168758)], 1⟩,
      ⟨1997099992, false, [(5, 578801112), (6, 423376071)], 1⟩,
      ⟨2618935353, false, [(6, 924091259), (7, 162544026)], 1⟩,
      ⟨3676270740, false, [(7, 1107405274)], 27257102⟩
    ]
  ]

private theorem valid10to11 : DualRows 10 11 :=
  DualRows.of_chunk rows10to11 rfl (by decide +kernel)

private noncomputable def rows11to12 : List (List LPEntry) :=
  [
    [
      ⟨624359057, false, [(1, 833032598), (2, 3829873)], 1⟩,
      ⟨786408022, false, [(2, 872106585), (3, 2989088)], 1⟩,
      ⟨965489457, false, [(2, 139995828), (3, 768398407)], 1⟩,
      ⟨1196689468, false, [(3, 183425863), (4, 755804241)], 1⟩,
      ⟨1469844683, false, [(4, 274514002), (5, 693300151)], 1⟩,
      ⟨1807544551, false, [(5, 786740060), (6, 262529078)], 1⟩,
      ⟨2412860818, false, [(6, 918482078), (7, 165851730)], 1⟩,
      ⟨3468031387, false, [(7, 1145542995)], 12239795⟩
    ]
  ]

private theorem valid11to12 : DualRows 11 12 :=
  DualRows.of_chunk rows11to12 rfl (by decide +kernel)

private noncomputable def rows12to13 : List (List LPEntry) :=
  [
    [
      ⟨525995619, false, [(1, 828800176), (2, 5717252)], 1⟩,
      ⟨675356554, false, [(2, 866359788), (3, 6249193)], 1⟩,
      ⟨842555929, false, [(2, 133634148), (3, 772007329)], 1⟩,
      ⟨1063171679, false, [(3, 175275483), (4, 761176414)], 1⟩,
      ⟨1322376590, false, [(4, 550086358), (5, 466891822)], 1⟩,
      ⟨1643314703, false, [(5, 781112286), (6, 265918762)], 1⟩,
      ⟨2232309990, false, [(6, 913567631), (7, 168749752)], 1⟩,
      ⟨3276138176, false, [(7, 1144337229)], 12533297⟩
    ]
  ]

private theorem valid12to13 : DualRows 12 13 :=
  DualRows.of_chunk rows12to13 rfl (by decide +kernel)

private noncomputable def rows13to14 : List (List LPEntry) :=
  [
    [
      ⟨451005555, false, [(1, 825573473), (2, 7156147)], 1⟩,
      ⟨588599049, false, [(2, 861870179), (3, 8796108)], 1⟩,
      ⟨745965346, false, [(2, 128635688), (3, 774842910)], 1⟩,
      ⟨952573364, false, [(3, 440431378), (4, 546063287)], 1⟩,
      ⟨1194960000, false, [(4, 544165327), (5, 470789536)], 1⟩,
      ⟨1501071482, false, [(5, 776237942), (6, 268854644)], 1⟩,
      ⟨2073360213, false, [(6, 909241148), (7, 171301057)], 1⟩,
      ⟨3099665287, false, [(7, 1143228357)], 12803214⟩
    ]
  ]

private theorem valid13to14 : DualRows 13 14 :=
  DualRows.of_chunk rows13to14 rfl (by decide +kernel)

private noncomputable def rows14to15 : List (List LPEntry) :=
  [
    [
      ⟨392620719, false, [(1, 823061267), (2, 8276425)], 1⟩, ⟨520613105, false, [(2, 872116857)], 1⟩,
      ⟨666606966, false, [(2, 356570635), (3, 595247150)], 1⟩,
      ⟨857131391, false, [(3, 435969086), (4, 548802188)], 1⟩,
      ⟨1085039620, false, [(4, 539057344), (5, 474152036)], 1⟩,
      ⟨1377661430, false, [(5, 772008967), (6, 271401812)], 1⟩,
      ⟨1930731783, false, [(6, 1019916116), (7, 96148795)], 1⟩,
      ⟨2937675173, false, [(7, 1142210488)], 13050979⟩
    ]
  ]

private theorem valid14to15 : DualRows 14 15 :=
  DualRows.of_chunk rows14to15 rfl (by decide +kernel)

private noncomputable def rows15to16 : List (List LPEntry) :=
  [
    [
      ⟨346965132, false, [(1, 821096779), (2, 9152456)], 1⟩, ⟨464802586, false, [(2, 871318478)], 1⟩,
      ⟨597984406, false, [(2, 353620972), (3, 596790108)], 1⟩,
      ⟨774971630, false, [(3, 432127791), (4, 551159929)], 1⟩,
      ⟨990167706, false, [(4, 534648660), (5, 477054198)], 1⟩,
      ⟨1269807110, false, [(5, 768313050), (6, 273627912)], 1⟩,
      ⟨1801237172, false, [(6, 1017763052), (7, 97300052)], 1⟩,
      ⟨2786650345, false, [(7, 1165603878)], 5809065⟩
    ]
  ]

private theorem valid15to16 : DualRows 15 16 :=
  DualRows.of_chunk rows15to16 rfl (by decide +kernel)

private noncomputable def rows16to17 : List (List LPEntry) :=
  [
    [
      ⟨309528581, false, [(1, 832166931)], 1⟩, ⟨416532278, false, [(1, 172588713), (2, 736286267)], 1⟩,
      ⟨538936615, false, [(2, 351082870), (3, 598117779)], 1⟩,
      ⟨704273510, false, [(3, 428822372), (4, 553188756)], 1⟩,
      ⟨907930706, false, [(4, 530827119), (5, 479569854)], 1⟩,
      ⟨1174656567, false, [(5, 765052463), (6, 275591807)], 1⟩,
      ⟨1683522555, false, [(6, 1015805849), (7, 98346580)], 1⟩,
      ⟨2645439485, false, [(7, 1165112416)], 5903528⟩
    ]
  ]

private theorem valid16to17 : DualRows 16 17 :=
  DualRows.of_chunk rows16to17 rfl (by decide +kernel)

private noncomputable def rows17to18 : List (List LPEntry) :=
  [
    [
      ⟨277185538, false, [(1, 831572535)], 1⟩, ⟨374820623, false, [(1, 170968083), (2, 736951061)], 1⟩,
      ⟨488210585, false, [(2, 348902469), (3, 599258339)], 1⟩,
      ⟨643271994, false, [(3, 425970309), (4, 554939318)], 1⟩,
      ⟨836121429, false, [(4, 527490152), (5, 481766523)], 1⟩,
      ⟨1088825158, false, [(5, 915490181), (6, 169425706)], 1⟩,
      ⟨1576336294, false, [(6, 1014023699), (7, 99299507)], 1⟩,
      ⟨2513512543, false, [(7, 1164653266)], 5991781⟩
    ]
  ]

private theorem valid17to18 : DualRows 17 18 :=
  DualRows.of_chunk rows17to18 rfl (by decide +kernel)

private noncomputable def rows18to19 : List (List LPEntry) :=
  [
    [
      ⟨249274246, false, [(1, 831059586)], 1⟩, ⟨339004263, false, [(1, 169576504), (2, 737521896)], 1⟩,
      ⟨444566364, false, [(2, 347026471), (3, 600239666)], 1⟩,
      ⟨590330671, false, [(3, 423495092), (4, 556458577)], 1⟩,
      ⟨772435994, false, [(4, 524530699), (5, 483714681)], 1⟩,
      ⟨1011099719, false, [(5, 913713840), (6, 170405649)], 1⟩,
      ⟨1478572746, false, [(6, 1012398216), (7, 100168663)], 1⟩,
      ⟨2390353063, false, [(7, 1164224629)], 6074169⟩
    ]
  ]

private theorem valid18to19 : DualRows 18 19 :=
  DualRows.of_chunk rows18to19 rfl (by decide +kernel)

private noncomputable def rows19to20 : List (List LPEntry) :=
  [
    [
      ⟨225311247, false, [(0, 95981403), (1, 759954802)], 1⟩,
      ⟨308235377, false, [(1, 168381036), (2, 738012285)], 1⟩,
      ⟨406840245, false, [(2, 345404857), (3, 601087926)], 1⟩,
      ⟨543827459, false, [(3, 421320882), (4, 557793081)], 1⟩,
      ⟨715287512, false, [(4, 733363043), (5, 323768391)], 1⟩,
      ⟨940684146, false, [(5, 912104560), (6, 171293430)], 1⟩,
      ⟨1389257640, false, [(6, 1010913203), (7, 100962708)], 1⟩,
      ⟨2275073983, false, [(7, 1178100535)], 2690354⟩
    ]
  ]

private theorem valid19to20 : DualRows 19 20 :=
  DualRows.of_chunk rows19to20 rfl (by decide +kernel)

private noncomputable def rows20to21 : List (List LPEntry) :=
  [
    [
      ⟨204665720, false, [(0, 95466048), (1, 759954802)], 1⟩,
      ⟨281692120, false, [(1, 167349746), (2, 738435327)], 1⟩,
      ⟨373905025, false, [(2, 343989174), (3, 601828465)], 1⟩,
      ⟨502476997, false, [(3, 419387583), (4, 558979717)], 1⟩,
      ⟨663316862, false, [(4, 731640557), (5, 324828671)], 1⟩,
      ⟨876840981, false, [(5, 910645485), (6, 172098348)], 1⟩,
      ⟨1307187583, false, [(6, 1083559777), (7, 56325676)], 1⟩,
      ⟨2166265620, false, [(7, 1177890785)], 2722189⟩
    ]
  ]

private theorem valid20to21 : DualRows 20 21 :=
  DualRows.of_chunk rows20to21 rfl (by decide +kernel)

private noncomputable def rows21to22 : List (List LPEntry) :=
  [
    [
      ⟨186873506, false, [(0, 95021917), (1, 759954802)], 1⟩,
      ⟨258582913, false, [(1, 166451880), (2, 738803638)], 1⟩,
      ⟨344812899, false, [(2, 342738682), (3, 602482592)], 1⟩,
      ⟨465218902, false, [(3, 417645619), (4, 560048913)], 1⟩,
      ⟨616138426, false, [(4, 730076902), (5, 325791183)], 1⟩,
      ⟨818848198, false, [(5, 909320116), (6, 172829506)], 1⟩,
      ⟨1230960143, false, [(6, 1082785589), (7, 56701037)], 1⟩,
      ⟨2063600306, false, [(7, 1177692876)], 2752227⟩
    ]
  ]

private theorem valid21to22 : DualRows 21 22 :=
  DualRows.of_chunk rows21to22 rfl (by decide +kernel)

private noncomputable def rows22to23 : List (List LPEntry) :=
  [
    [
      ⟨171409021, false, [(0, 94635892), (1, 759954802)], 1⟩,
      ⟨238230686, false, [(1, 165661132), (2, 739128009)], 1⟩,
      ⟨318779494, false, [(2, 341619666), (3, 603067946)], 1⟩,
      ⟨431512613, false, [(3, 416069716), (4, 561016184)], 1⟩,
      ⟨573328262, false, [(4, 728658027), (5, 326664575)], 1⟩,
      ⟨765970343, false, [(5, 908111643), (6, 173496176)], 1⟩,
      ⟨1160118656, false, [(6, 1082066101), (7, 57049878)], 1⟩,
      ⟨1966762844, false, [(7, 1177506203)], 2780559⟩
    ]
  ]

private theorem valid22to23 : DualRows 22 23 :=
  DualRows.of_chunk rows22to23 rfl (by decide +kernel)

private noncomputable def rows23to24 : List (List LPEntry) :=
  [
    [
      ⟨157814148, false, [(0, 94296535), (1, 759954802)], 1⟩,
      ⟨220073655, false, [(1, 164955674), (2, 739417392)], 1⟩,
      ⟨295320746, false, [(2, 340611318), (3, 603595408)], 1⟩,
      ⟨400979343, false, [(3, 414642164), (4, 561892398)], 1⟩,
      ⟨534437622, false, [(4, 727369058), (5, 327458003)], 1⟩,
      ⟨717596474, false, [(5, 907006105), (6, 174106061)], 1⟩,
      ⟨1094244333, false, [(6, 1081397062), (7, 57374258)], 1⟩,
      ⟨1875450545, false, [(7, 1177330180)], 2807275⟩
    ]
  ]

private theorem valid23to24 : DualRows 23 24 :=
  DualRows.of_chunk rows23to24 rfl (by decide +kernel)

private noncomputable def rows24to25 : List (List LPEntry) :=
  [
    [
      ⟨145707945, false, [(0, 93994339), (1, 759954802)], 1⟩,
      ⟨203745764, false, [(1, 164321284), (2, 739677624)], 1⟩,
      ⟨274115873, false, [(2, 339699850), (3, 604072194)], 1⟩,
      ⟨373132396, false, [(3, 627939326), (4, 401325213)], 1⟩,
      ⟨499037247, false, [(4, 726195769), (5, 328180224)], 1⟩,
      ⟨673214943, false, [(5, 905991807), (6, 174665612)], 1⟩,
      ⟨1032953421, false, [(6, 1080774573), (7, 57676069)], 1⟩,
      ⟨1789115126, false, [(7, 1185489521)], 1238850⟩
    ]
  ]

private theorem valid24to25 : DualRows 24 25 :=
  DualRows.of_chunk rows24to25 rfl (by decide +kernel)

private noncomputable def rows25to26 : List (List LPEntry) :=
  [
    [
      ⟨134835913, false, [(0, 93722951), (1, 759954802)], 1⟩,
      ⟨189005228, false, [(1, 163748567), (2, 739912556)], 1⟩,
      ⟨254837812, false, [(2, 338871205), (3, 604505655)], 1⟩,
      ⟨347706050, false, [(3, 627028821), (4, 401845625)], 1⟩,
      ⟨466736766, false, [(4, 725125220), (5, 328839203)], 1⟩,
      ⟨632393634, false, [(5, 905058876), (6, 175180277)], 1⟩,
      ⟨975882444, false, [(6, 1080194943), (7, 57957100)], 1⟩,
      ⟨1707169134, false, [(7, 1185402025)], 1249336⟩
    ]
  ]

private theorem valid25to26 : DualRows 25 26 :=
  DualRows.of_chunk rows25to26 rfl (by decide +kernel)

private noncomputable def rows26to27 : List (List LPEntry) :=
  [
    [
      ⟨125029653, false, [(0, 93478166), (1, 759954802)], 1⟩,
      ⟨175623779, false, [(1, 163228656), (2, 740125827)], 1⟩,
      ⟨237265879, false, [(2, 338115895), (3, 604900754)], 1⟩,
      ⟨324506935, false, [(3, 626198072), (4, 402320451)], 1⟩,
      ⟨437190684, false, [(4, 724145962), (5, 329441988)], 1⟩,
      ⟨594762803, false, [(5, 904198859), (6, 175654717)], 1⟩,
      ⟨922684555, false, [(6, 1079654649), (7, 58219059)], 1⟩,
      ⟨1629400599, false, [(7, 1185318990)], 1259288⟩
    ]
  ]

private theorem valid26to27 : DualRows 26 27 :=
  DualRows.of_chunk rows26to27 rfl (by decide +kernel)

private noncomputable def rows27to28 : List (List LPEntry) :=
  [
    [
      ⟨116135976, false, [(0, 93256162), (1, 759954802)], 1⟩,
      ⟨163438686, false, [(1, 162755226), (2, 740320031)], 1⟩,
      ⟨221244212, false, [(2, 337427222), (3, 605260997)], 1⟩,
      ⟨303323836, false, [(3, 625439515), (4, 402754014)], 1⟩,
      ⟨410097119, false, [(4, 723247988), (5, 329994738)], 1⟩,
      ⟨560001587, false, [(5, 903404425), (6, 176092977)], 1⟩,
      ⟨873045617, false, [(6, 1079150501), (7, 58463492)], 1⟩,
      ⟨1555606634, false, [(7, 1185240199)], 1268731⟩
    ]
  ]

private theorem valid27to28 : DualRows 27 28 :=
  DualRows.of_chunk rows27to28 rfl (by decide +kernel)

private noncomputable def rows28to29 : List (List LPEntry) :=
  [
    [
      ⟨108043144, false, [(0, 93054148), (1, 759954802)], 1⟩,
      ⟨152334753, false, [(1, 162323803), (2, 740497004)], 1⟩,
      ⟨206626362, false, [(2, 336798890), (3, 605589675)], 1⟩,
      ⟨283951074, false, [(3, 624745786), (4, 403150524)], 1⟩,
      ⟨385193280, false, [(4, 722422590), (5, 330502814)], 1⟩,
      ⟨527597579, false, [(5, 1009228560), (6, 107814871)], 1⟩,
      ⟨826681082, false, [(6, 1078679609), (7, 58691802)], 1⟩,
      ⟨1485593176, false, [(7, 1185165444)], 1277690⟩
    ]
  ]

private theorem valid28to29 : DualRows 28 29 :=
  DualRows.of_chunk rows28to29 rfl (by decide +kernel)

private noncomputable def rows29to30 : List (List LPEntry) :=
  [
    [
      ⟨100671756, false, [(0, 92870143), (1, 759954802)], 1⟩,
      ⟨142208888, false, [(1, 161930382), (2, 740658388)], 1⟩,
      ⟨193271456, false, [(2, 336224845), (3, 605889956)], 1⟩,
      ⟨266198811, false, [(3, 624110086), (4, 403513867)], 1⟩,
      ⟨362188873, false, [(4, 721660145), (5, 330972139)], 1⟩,
      ⟨497386459, false, [(5, 1008768083), (6, 108047537)], 1⟩,
      ⟨783333103, false, [(6, 1078239354), (7, 58905258)], 1⟩,
      ⟨1419075492, false, [(7, 1189882186)], 562539⟩
    ]
  ]

private theorem valid29to30 : DualRows 29 30 :=
  DualRows.of_chunk rows29to30 rfl (by decide +kernel)

private noncomputable def rows30to31 : List (List LPEntry) :=
  [
    [
      ⟨93952384, false, [(0, 92702413), (1, 759954802)], 1⟩,
      ⟨132963112, false, [(1, 161571154), (2, 740805746)], 1⟩,
      ⟨181048105, false, [(2, 335699438), (3, 606164794)], 1⟩,
      ⟨249876614, false, [(3, 623525597), (4, 403847941)], 1⟩,
      ⟨340870417, false, [(4, 720953578), (5, 331407068)], 1⟩,
      ⟨469215292, false, [(5, 1008338698), (6, 108264494)], 1⟩,
      ⟨742557800, false, [(6, 1125266108), (7, 32737840)], 1⟩,
      ⟨1355723542, false, [(7, 1189844720)], 566085⟩
    ]
  ]

private theorem valid30to31 : DualRows 30 31 :=
  DualRows.of_chunk rows30to31 rfl (by decide +kernel)

theorem cert_lp_shard0_rows : DualRows 10 31 :=
  (DualRows.join (DualRows.join (DualRows.join (DualRows.join valid10to11 valid11to12) (DualRows.join valid12to13 (DualRows.join valid13to14 valid14to15))) (DualRows.join (DualRows.join valid15to16 valid16to17) (DualRows.join valid17to18 (DualRows.join valid18to19 valid19to20)))) (DualRows.join (DualRows.join (DualRows.join valid20to21 valid21to22) (DualRows.join valid22to23 (DualRows.join valid23to24 valid24to25))) (DualRows.join (DualRows.join valid25to26 (DualRows.join valid26to27 valid27to28)) (DualRows.join valid28to29 (DualRows.join valid29to30 valid30to31)))))

end Av1324C30aLB
