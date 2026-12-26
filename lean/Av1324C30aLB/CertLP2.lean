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
      ⟨25501859, false, [(0, 94261520), (1, 756409351)], 1⟩,
      ⟨36772330, false, [(1, 159365693), (2, 740421536)], 1⟩,
      ⟨50959300, false, [(2, 528047306), (3, 465198364)], 1⟩,
      ⟨72066975, false, [(3, 617630681), (4, 406329479)], 1⟩,
      ⟨100921658, false, [(4, 869498514), (5, 223600297)], 1⟩,
      ⟨143479734, false, [(5, 1002780770), (6, 110429692)], 1⟩,
      ⟨241353198, false, [(6, 1151299169), (7, 18823145)], 1⟩,
      ⟨496583655, false, [(7, 1194016257)], 21787⟩
    ]
  ]

private theorem valid52to53 : ValidRows 52 53 :=
  ValidRows.of_chunk rows52to53 rfl (by decide +kernel)

private noncomputable def rows53to54 : List (List LPEntry) :=
  [
    [
      ⟨24196330, false, [(0, 94229030), (1, 756409351)], 1⟩,
      ⟨34904061, false, [(1, 159293296), (2, 740451260)], 1⟩,
      ⟨48390235, false, [(2, 527955872), (3, 465242481)], 1⟩,
      ⟨68475263, false, [(3, 617502492), (4, 406402759)], 1⟩,
      ⟨95952059, false, [(4, 869381466), (5, 223667676)], 1⟩,
      ⟨136547158, false, [(5, 1002675497), (6, 110482889)], 1⟩,
      ⟨229980867, false, [(6, 1151256253), (7, 18840254)], 1⟩,
      ⟨474948428, false, [(7, 1194015065)], 21830⟩
    ]
  ]

private theorem valid53to54 : ValidRows 53 54 :=
  ValidRows.of_chunk rows53to54 rfl (by decide +kernel)

private noncomputable def rows54to55 : List (List LPEntry) :=
  [
    [
      ⟨22965665, false, [(0, 94198403), (1, 756409351)], 1⟩,
      ⟨33141743, false, [(1, 159225006), (2, 740479299)], 1⟩,
      ⟨45965078, false, [(2, 527869561), (3, 465284127)], 1⟩,
      ⟨65080821, false, [(3, 617381344), (4, 406472014)], 1⟩,
      ⟨91249397, false, [(4, 869270705), (5, 223731436)], 1⟩,
      ⟨129973509, false, [(5, 1002575674), (6, 110533331)], 1⟩,
      ⟨219169663, false, [(6, 1151215454), (7, 18856519)], 1⟩,
      ⟨454263318, false, [(7, 1194013925)], 21871⟩
    ]
  ]

private theorem valid54to55 : ValidRows 54 55 :=
  ValidRows.of_chunk rows54to55 rfl (by decide +kernel)

private noncomputable def rows55to56 : List (List LPEntry) :=
  [
    [
      ⟨21804912, false, [(0, 94169516), (1, 756409351)], 1⟩,
      ⟨31478391, false, [(1, 159160550), (2, 740505762)], 1⟩,
      ⟨43674411, false, [(2, 527788036), (3, 465323463)], 1⟩,
      ⟨61870992, false, [(3, 617266784), (4, 406537502)], 1⟩,
      ⟨86797083, false, [(4, 869165840), (5, 223791801)], 1⟩,
      ⟨123737930, false, [(5, 1002480985), (6, 110581179)], 1⟩,
      ⟨208890292, false, [(6, 1151176662), (7, 18871984)], 1⟩,
      ⟨434486566, false, [(7, 1194284380)], 9566⟩
    ]
  ]

private theorem valid55to56 : ValidRows 55 56 :=
  ValidRows.of_chunk rows55to56 rfl (by decide +kernel)

private noncomputable def rows56to57 : List (List LPEntry) :=
  [
    [
      ⟨20709456, false, [(0, 94142254), (1, 756409351)], 1⟩,
      ⟨29907512, false, [(1, 159099677), (2, 740530755)], 1⟩,
      ⟨41509518, false, [(2, 527710987), (3, 465360639)], 1⟩,
      ⟨58834090, false, [(3, 617158396), (4, 406599463)], 1⟩,
      ⟨82579802, false, [(4, 869066512), (5, 223848980)], 1⟩,
      ⟨117821049, false, [(5, 1002391135), (6, 110626582)], 1⟩,
      ⟨199115088, false, [(6, 1151139773), (7, 18886690)], 1⟩,
      ⟨415574074, false, [(7, 1194283803)], 9582⟩
    ]
  ]

private theorem valid56to57 : ValidRows 56 57 :=
  ValidRows.of_chunk rows56to57 rfl (by decide +kernel)

private noncomputable def rows57to58 : List (List LPEntry) :=
  [
    [
      ⟨19675006, false, [(0, 94116510), (1, 756409351)], 1⟩,
      ⟨28423095, false, [(1, 159042155), (2, 740554372)], 1⟩,
      ⟨39462341, false, [(2, 527638128), (3, 465395794)], 1⟩,
      ⟨55959331, false, [(3, 617055796), (4, 406658115)], 1⟩,
      ⟨78583395, false, [(4, 868972385), (5, 223903164)], 1⟩,
      ⟨112204837, false, [(5, 1002305852), (6, 110669677)], 1⟩,
      ⟨189817854, false, [(6, 1151104688), (7, 18900678)], 1⟩,
      ⟨397488096, false, [(7, 1194283251)], 9598⟩
    ]
  ]

private theorem valid57to58 : ValidRows 57 58 :=
  ValidRows.of_chunk rows57to58 rfl (by decide +kernel)

private noncomputable def rows58to59 : List (List LPEntry) :=
  [
    [
      ⟨18697587, false, [(0, 94092185), (1, 756409351)], 1⟩,
      ⟨27019585, false, [(1, 158987769), (2, 740576701)], 1⟩,
      ⟨37525440, false, [(2, 527569193), (3, 465429055)], 1⟩,
      ⟨53236756, false, [(3, 616958627), (4, 406713662)], 1⟩,
      ⟨74794753, false, [(4, 868883152), (5, 223954532)], 1⟩,
      ⟨106872474, false, [(5, 1002224878), (6, 110710594)], 1⟩,
      ⟨180973848, false, [(6, 1151071313), (7, 18913983)], 1⟩,
      ⟨380192525, false, [(7, 1194282723)], 9613⟩
    ]
  ]

private theorem valid58to59 : ValidRows 58 59 :=
  ValidRows.of_chunk rows58to59 rfl (by decide +kernel)

private noncomputable def rows59to60 : List (List LPEntry) :=
  [
    [
      ⟨17773528, false, [(0, 94069188), (1, 756409351)], 1⟩,
      ⟨25691850, false, [(1, 158936318), (2, 740597826)], 1⟩,
      ⟨35691946, false, [(2, 527503939), (3, 465460541)], 1⟩,
      ⟨50657155, false, [(3, 616866560), (4, 406766292)], 1⟩,
      ⟨71201718, false, [(4, 868798525), (5, 224003247)], 1⟩,
      ⟨101808247, false, [(5, 1002147976), (6, 110749454)], 1⟩,
      ⟨172559696, false, [(6, 1151039560), (7, 18926642)], 1⟩,
      ⟨363652830, false, [(7, 1194282218)], 9627⟩
    ]
  ]

private theorem valid59to60 : ValidRows 59 60 :=
  ValidRows.of_chunk rows59to60 rfl (by decide +kernel)

private noncomputable def rows60to61 : List (List LPEntry) :=
  [
    [
      ⟨16899436, false, [(0, 94047435), (1, 756409351)], 1⟩,
      ⟨24435154, false, [(1, 158887621), (2, 740617820)], 1⟩,
      ⟨33955512, false, [(2, 527442139), (3, 465490360)], 1⟩,
      ⟨48212005, false, [(3, 616779292), (4, 406816179)], 1⟩,
      ⟨67792993, false, [(4, 868718240), (5, 224049463)], 1⟩,
      ⟨96993787, false, [(5, 1075127817), (6, 67659471)], 1⟩,
      ⟨164553312, false, [(6, 1151009346), (7, 18938687)], 1⟩,
      ⟨347835994, false, [(7, 1194281736)], 9641⟩
    ]
  ]

private theorem valid60to61 : ValidRows 60 61 :=
  ValidRows.of_chunk rows60to61 rfl (by decide +kernel)

private noncomputable def rows61to62 : List (List LPEntry) :=
  [
    [
      ⟨16072180, false, [(0, 94026848), (1, 756409351)], 1⟩,
      ⟨23245121, false, [(1, 158841506), (2, 740636753)], 1⟩,
      ⟨32310268, false, [(2, 527383585), (3, 465518612)], 1⟩,
      ⟨45893401, false, [(3, 616696541), (4, 406863485)], 1⟩,
      ⟨64557408, false, [(4, 868642033), (5, 224093332)], 1⟩,
      ⟨92414564, false, [(5, 1075081450), (6, 67680930)], 1⟩,
      ⟨156933822, false, [(6, 1150980592), (7, 18950150)], 1⟩,
      ⟨332709151, false, [(7, 1194433033)], 4215⟩
    ]
  ]

private theorem valid61to62 : ValidRows 61 62 :=
  ValidRows.of_chunk rows61to62 rfl (by decide +kernel)

private noncomputable def rows62to63 : List (List LPEntry) :=
  [
    [
      ⟨15288870, false, [(0, 94007354), (1, 756409351)], 1⟩,
      ⟨22117705, false, [(1, 158797818), (2, 740654690)], 1⟩,
      ⟨30750778, false, [(2, 527328083), (3, 465545392)], 1⟩,
      ⟨43693786, false, [(3, 616618036), (4, 406908362)], 1⟩,
      ⟨61484571, false, [(4, 868569659), (5, 224134994)], 1⟩,
      ⟨88058927, false, [(5, 1075037347), (6, 67701342)], 1⟩,
      ⟨149681475, false, [(6, 1150953223), (7, 18961061)], 1⟩,
      ⟨318241601, false, [(7, 1194432789)], 4221⟩
    ]
  ]

private theorem valid62to63 : ValidRows 62 63 :=
  ValidRows.of_chunk rows62to63 rfl (by decide +kernel)

private noncomputable def rows63to64 : List (List LPEntry) :=
  [
    [
      ⟨14546830, false, [(0, 93988887), (1, 756409351)], 1⟩,
      ⟨21049161, false, [(1, 158756412), (2, 740671690)], 1⟩,
      ⟨29271922, false, [(2, 527275450), (3, 465570788)], 1⟩,
      ⟨41606034, false, [(3, 616543524), (4, 406950957)], 1⟩,
      ⟨58565148, false, [(4, 868500898), (5, 224174576)], 1⟩,
      ⟨83915763, false, [(5, 1074995396), (6, 67720758)], 1⟩,
      ⟨142777587, false, [(6, 1150927170), (7, 18971448)], 1⟩,
      ⟨304404609, false, [(7, 1194432555)], 4226⟩
    ]
  ]

private theorem valid63to64 : ValidRows 63 64 :=
  ValidRows.of_chunk rows63to64 rfl (by decide +kernel)

private noncomputable def rows64to65 : List (List LPEntry) :=
  [
    [
      ⟨13843588, false, [(0, 93971386), (1, 756409351)], 1⟩,
      ⟨20035969, false, [(1, 158717150), (2, 740687810)], 1⟩,
      ⟨27868873, false, [(2, 527225515), (3, 465594881)], 1⟩,
      ⟨39623573, false, [(3, 616472769), (4, 406991405)], 1⟩,
      ⟨55790643, false, [(4, 868435551), (5, 224212194)], 1⟩,
      ⟨79974482, false, [(5, 1074955489), (6, 67739228)], 1⟩,
      ⟨136204492, false, [(6, 1150902365), (7, 18981337)], 1⟩,
      ⟨291170700, false, [(7, 1194432331)], 4231⟩
    ]
  ]

private theorem valid64to65 : ValidRows 64 65 :=
  ValidRows.of_chunk rows64to65 rfl (by decide +kernel)

private noncomputable def rows65to66 : List (List LPEntry) :=
  [
    [
      ⟨13176821, false, [(0, 93954792), (1, 756409351)], 1⟩,
      ⟨19074815, false, [(1, 158679905), (2, 740703102)], 1⟩,
      ⟨26537135, false, [(2, 527178119), (3, 465617751)], 1⟩,
      ⟨37740381, false, [(3, 616405558), (4, 407029826)], 1⟩,
      ⟨53153235, false, [(4, 868373432), (5, 224247952)], 1⟩,
      ⟨76224997, false, [(5, 1074917524), (6, 67756799)], 1⟩,
      ⟨129945480, false, [(6, 1150878745), (7, 18990753)], 1⟩,
      ⟨278513595, false, [(7, 1194432118)], 4236⟩
    ]
  ]

private theorem valid65to66 : ValidRows 65 66 :=
  ValidRows.of_chunk rows65to66 rfl (by decide +kernel)

private noncomputable def rows66to67 : List (List LPEntry) :=
  [
    [
      ⟨12544344, false, [(0, 93939052), (1, 756409351)], 1⟩,
      ⟨18162605, false, [(1, 158644556), (2, 740717615)], 1⟩,
      ⟨25272558, false, [(2, 527133112), (3, 465639466)], 1⟩,
      ⟨35950930, false, [(3, 616341692), (4, 407066335)], 1⟩,
      ⟨50645665, false, [(4, 868314372), (5, 224281951)], 1⟩,
      ⟨72657713, false, [(5, 1074881404), (6, 67773517)], 1⟩,
      ⟨123984744, false, [(6, 1150856250), (7, 18999721)], 1⟩,
      ⟨266407875, false, [(7, 1194516453)], 1851⟩
    ]
  ]

private theorem valid66to67 : ValidRows 66 67 :=
  ValidRows.of_chunk rows66to67 rfl (by decide +kernel)

private noncomputable def rows67to68 : List (List LPEntry) :=
  [
    [
      ⟨11944114, false, [(0, 93924115), (1, 756409351)], 1⟩,
      ⟨17296481, false, [(1, 158610993), (2, 740731395)], 1⟩,
      ⟨24071325, false, [(2, 527090360), (3, 465660094)], 1⟩,
      ⟨34250118, false, [(3, 616280990), (4, 407101036)], 1⟩,
      ⟨48261155, false, [(4, 868258210), (5, 224314280)], 1⟩,
      ⟨69263502, false, [(5, 1074847036), (6, 67789423)], 1⟩,
      ⟨118307322, false, [(6, 1150834825), (7, 19008262)], 1⟩,
      ⟨254828973, false, [(7, 1194516345)], 1853⟩
    ]
  ]

private theorem valid67to68 : ValidRows 67 68 :=
  ValidRows.of_chunk rows67to68 rfl (by decide +kernel)

private noncomputable def rows68to69 : List (List LPEntry) :=
  [
    [
      ⟨11374245, false, [(0, 93909932), (1, 756409351)], 1⟩,
      ⟨16473811, false, [(1, 158579114), (2, 740744484)], 1⟩,
      ⟨22929917, false, [(2, 527049738), (3, 465679695)], 1⟩,
      ⟨32633211, false, [(3, 616223282), (4, 407134025)], 1⟩,
      ⟨45993346, false, [(4, 868204797), (5, 224345028)], 1⟩,
      ⟨66033689, false, [(5, 1074814332), (6, 67804559)], 1⟩,
      ⟨112899044, false, [(6, 1150814416), (7, 19016399)], 1⟩,
      ⟨243753965, false, [(7, 1194516241)], 1855⟩
    ]
  ]

private theorem valid68to69 : ValidRows 68 69 :=
  ValidRows.of_chunk rows68to69 rfl (by decide +kernel)

private noncomputable def rows69to70 : List (List LPEntry) :=
  [
    [
      ⟨10832998, false, [(0, 93896463), (1, 756409351)], 1⟩,
      ⟨15692170, false, [(1, 158548825), (2, 740756920)], 1⟩,
      ⟨21845079, false, [(2, 527011128), (3, 465698324)], 1⟩,
      ⟨31095795, false, [(3, 616168411), (4, 407165392)], 1⟩,
      ⟨43836252, false, [(4, 868153991), (5, 224374274)], 1⟩,
      ⟨62960032, false, [(5, 1074783210), (6, 67818963)], 1⟩,
      ⟨107746498, false, [(6, 1150794971), (7, 19024151)], 1⟩,
      ⟨233160926, false, [(7, 1194516142)], 1857⟩
    ]
  ]

private theorem valid69to70 : ValidRows 69 70 :=
  ValidRows.of_chunk rows69to70 rfl (by decide +kernel)

private noncomputable def rows70to71 : List (List LPEntry) :=
  [
    [
      ⟨10318771, false, [(0, 93883665), (1, 756409351)], 1⟩,
      ⟨14949318, false, [(1, 158520040), (2, 740768738)], 1⟩,
      ⟨20813787, false, [(2, 526974424), (3, 465716034)], 1⟩,
      ⟨29633735, false, [(3, 616116230), (4, 407195222)], 1⟩,
      ⟨41784224, false, [(4, 868105660), (5, 224402096)], 1⟩,
      ⟨60034703, false, [(5, 1074753590), (6, 67832672)], 1⟩,
      ⟨102836984, false, [(6, 1150776444), (7, 19031537)], 1⟩,
      ⟨223028883, false, [(7, 1194516047)], 1859⟩
    ]
  ]

private theorem valid70to71 : ValidRows 70 71 :=
  ValidRows.of_chunk rows70to71 rfl (by decide +kernel)

private noncomputable def rows71to72 : List (List LPEntry) :=
  [
    [
      ⟨9830085, false, [(0, 93871504), (1, 756409351)], 1⟩,
      ⟨14243172, false, [(1, 158492676), (2, 740779973)], 1⟩,
      ⟨19833220, false, [(2, 526939526), (3, 465732873)], 1⟩,
      ⟨28243145, false, [(3, 616066600), (4, 407223593)], 1⟩,
      ⟨39831924, false, [(4, 868059678), (5, 224428566)], 1⟩,
      ⟨57250268, false, [(5, 1074725397), (6, 67845720)], 1⟩,
      ⟨98158476, false, [(6, 1150758789), (7, 19038575)], 1⟩, ⟨213337768, false, [(7, 1194515956)], 1860⟩
    ]
  ]

private theorem valid71to72 : ValidRows 71 72 :=
  ValidRows.of_chunk rows71to72 rfl (by decide +kernel)

private noncomputable def rows72to73 : List (List LPEntry) :=
  [
    [
      ⟨9365565, false, [(0, 93859943), (1, 756409351)], 1⟩,
      ⟨13571793, false, [(1, 158466660), (2, 740790655)], 1⟩,
      ⟨18900734, false, [(2, 526906339), (3, 465748886)], 1⟩,
      ⟨26920363, false, [(3, 616019389), (4, 407250581)], 1⟩,
      ⟨37974302, false, [(4, 868015926), (5, 224453752)], 1⟩,
      ⟨54599673, false, [(5, 1074698558), (6, 67858142)], 1⟩,
      ⟨93699581, false, [(6, 1150741962), (7, 19045284)], 1⟩, ⟨204068044, false, [(7, 1194562946)], 813⟩
    ]
  ]

private theorem valid72to73 : ValidRows 72 73 :=
  ValidRows.of_chunk rows72to73 rfl (by decide +kernel)

theorem cert_lp_shard2_rows : ValidRows 52 73 :=
  (ValidRows.join (ValidRows.join (ValidRows.join (ValidRows.join valid52to53 valid53to54) (ValidRows.join valid54to55 (ValidRows.join valid55to56 valid56to57))) (ValidRows.join (ValidRows.join valid57to58 valid58to59) (ValidRows.join valid59to60 (ValidRows.join valid60to61 valid61to62)))) (ValidRows.join (ValidRows.join (ValidRows.join valid62to63 valid63to64) (ValidRows.join valid64to65 (ValidRows.join valid65to66 valid66to67))) (ValidRows.join (ValidRows.join valid67to68 (ValidRows.join valid68to69 valid69to70)) (ValidRows.join valid70to71 (ValidRows.join valid71to72 valid72to73)))))

end Av1324C30aLB
