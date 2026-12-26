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
      ⟨9209439, false, [(0, 90587053), (1, 759954802)], 1⟩,
      ⟨13338893, false, [(1, 156923375), (2, 742712297)], 1⟩,
      ⟨18579608, false, [(2, 526173024), (3, 467067844)], 1⟩,
      ⟨26469522, false, [(3, 615525498), (4, 408420507)], 1⟩,
      ⟨37348071, false, [(4, 868175818), (5, 225154212)], 1⟩,
      ⟨53721991, false, [(5, 1075482371), (6, 68087320)], 1⟩,
      ⟨92289980, false, [(6, 1151780812), (7, 19115285)], 1⟩, ⟨201446153, false, [(7, 1195767474)], 845⟩
    ]
  ]

private theorem valid73to74 : DualRows 73 74 :=
  DualRows.of_chunk rows73to74 rfl (by decide +kernel)

private noncomputable def rows74to75 : List (List LPEntry) :=
  [
    [
      ⟨8779562, false, [(0, 90576322), (1, 759954802)], 1⟩,
      ⟨12717746, false, [(1, 156899241), (2, 742722197)], 1⟩,
      ⟨17716561, false, [(2, 526142210), (3, 467082707)], 1⟩,
      ⟨25244594, false, [(3, 615481632), (4, 408445580)], 1⟩,
      ⟨35626947, false, [(4, 868135132), (5, 225177630)], 1⟩,
      ⟨51264005, false, [(5, 1075457385), (6, 68098883)], 1⟩,
      ⟨88145421, false, [(6, 1151765105), (7, 19121546)], 1⟩, ⟨192771447, false, [(7, 1195767428)], 846⟩
    ]
  ]

private theorem valid74to75 : DualRows 74 75 :=
  DualRows.of_chunk rows74to75 rfl (by decide +kernel)

private noncomputable def rows75to76 : List (List LPEntry) :=
  [
    [
      ⟨8370582, false, [(0, 90566113), (1, 759954802)], 1⟩,
      ⟨12126697, false, [(1, 156876277), (2, 742731617)], 1⟩,
      ⟨16895199, false, [(2, 526112884), (3, 467096851)], 1⟩,
      ⟨24078552, false, [(3, 615439877), (4, 408469445)], 1⟩,
      ⟨33988139, false, [(4, 868096393), (5, 225199928)], 1⟩,
      ⟨48922536, false, [(5, 1075433583), (6, 68109898)], 1⟩,
      ⟨84192541, false, [(6, 1151750126), (7, 19127518)], 1⟩, ⟨184470577, false, [(7, 1195767385)], 846⟩
    ]
  ]

private theorem valid75to76 : DualRows 75 76 :=
  DualRows.of_chunk rows75to76 rfl (by decide +kernel)

private noncomputable def rows76to77 : List (List LPEntry) :=
  [
    [
      ⟨7981431, false, [(0, 90556399), (1, 759954802)], 1⟩,
      ⟨11564217, false, [(1, 156854423), (2, 742740581)], 1⟩,
      ⟨16113417, false, [(2, 526084972), (3, 467110315)], 1⟩,
      ⟨22968442, false, [(3, 615400124), (4, 408492167)], 1⟩,
      ⟨32427540, false, [(4, 868059503), (5, 225221162)], 1⟩,
      ⟨46691819, false, [(5, 1075410908), (6, 68120392)], 1⟩,
      ⟨80420455, false, [(6, 1170413954), (7, 10597558)], 1⟩, ⟨176527442, false, [(7, 1195767343)], 847⟩
    ]
  ]

private theorem valid76to77 : DualRows 76 77 :=
  DualRows.of_chunk rows76to77 rfl (by decide +kernel)

private noncomputable def rows77to78 : List (List LPEntry) :=
  [
    [
      ⟨7611100, false, [(0, 90547155), (1, 759954802)], 1⟩,
      ⟨11028862, false, [(1, 156833623), (2, 742749114)], 1⟩,
      ⟨15369222, false, [(2, 526058402), (3, 467123131)], 1⟩,
      ⟨21911464, false, [(3, 615362274), (4, 408513800)], 1⟩,
      ⟨30941255, false, [(4, 868024369), (5, 225241385)], 1⟩,
      ⟨44566296, false, [(5, 1075389301), (6, 68130391)], 1⟩,
      ⟨76819988, false, [(6, 1170405619), (7, 10600571)], 1⟩, ⟨168926539, false, [(7, 1195793716)], 371⟩
    ]
  ]

private theorem valid77to78 : DualRows 77 78 :=
  DualRows.of_chunk rows77to78 rfl (by decide +kernel)

private noncomputable def rows78to79 : List (List LPEntry) :=
  [
    [
      ⟨7258637, false, [(0, 90538357), (1, 759954802)], 1⟩,
      ⟨10519263, false, [(1, 156813823), (2, 742757236)], 1⟩,
      ⟨14660727, false, [(2, 526033106), (3, 467135332)], 1⟩,
      ⟨20904963, false, [(3, 615326232), (4, 408534401)], 1⟩,
      ⟨29525574, false, [(4, 867990904), (5, 225260647)], 1⟩,
      ⟨42540680, false, [(5, 1075368710), (6, 68139920)], 1⟩,
      ⟨73383181, false, [(6, 1170397663), (7, 10603447)], 1⟩, ⟨161653040, false, [(7, 1195793695)], 371⟩
    ]
  ]

private theorem valid78to79 : DualRows 78 79 :=
  DualRows.of_chunk rows78to79 rfl (by decide +kernel)

private noncomputable def rows79to80 : List (List LPEntry) :=
  [
    [
      ⟨6923140, false, [(0, 90529982), (1, 759954802)], 1⟩,
      ⟨10034126, false, [(1, 156794974), (2, 742764968)], 1⟩,
      ⟨13986143, false, [(2, 526009021), (3, 467146949)], 1⟩,
      ⟨19946417, false, [(3, 615291907), (4, 408554020)], 1⟩,
      ⟨28176964, false, [(4, 867959025), (5, 225278997)], 1⟩,
      ⟨40609986, false, [(5, 1075349084), (6, 68149003)], 1⟩,
      ⟨70102451, false, [(6, 1170390069), (7, 10606192)], 1⟩, ⟨154692843, false, [(7, 1195793674)], 371⟩
    ]
  ]

private theorem valid79to80 : DualRows 79 80 :=
  DualRows.of_chunk rows79to80 rfl (by decide +kernel)

private noncomputable def rows80to81 : List (List LPEntry) :=
  [
    [
      ⟨6603755, false, [(0, 90522010), (1, 759954802)], 1⟩,
      ⟨9572225, false, [(1, 156777028), (2, 742772329)], 1⟩,
      ⟨13343773, false, [(2, 525986086), (3, 467158012)], 1⟩,
      ⟨19033427, false, [(3, 615259213), (4, 408572706)], 1⟩,
      ⟨26892072, false, [(4, 867928651), (5, 225296479)], 1⟩,
      ⟨38769506, false, [(5, 1075330375), (6, 68157661)], 1⟩,
      ⟨66970574, false, [(6, 1170382819), (7, 10608812)], 1⟩, ⟨148032460, false, [(7, 1195793655)], 372⟩
    ]
  ]

private theorem valid80to81 : DualRows 80 81 :=
  DualRows.of_chunk rows80to81 rfl (by decide +kernel)

private noncomputable def rows81to82 : List (List LPEntry) :=
  [
    [
      ⟨6299674, false, [(0, 90514419), (1, 759954802)], 1⟩,
      ⟨9132395, false, [(1, 156759939), (2, 742779339)], 1⟩,
      ⟨12732004, false, [(2, 525964244), (3, 467168547)], 1⟩,
      ⟨18163714, false, [(3, 615228069), (4, 408590507)], 1⟩,
      ⟨25667716, false, [(4, 867899709), (5, 225313138)], 1⟩,
      ⟨37014795, false, [(5, 1075312538), (6, 68165916)], 1⟩,
      ⟨63980670, false, [(6, 1170375898), (7, 10611314)], 1⟩, ⟨141658970, false, [(7, 1195793637)], 372⟩
    ]
  ]

private theorem valid81to82 : DualRows 81 82 :=
  DualRows.of_chunk rows81to82 rfl (by decide +kernel)

private noncomputable def rows82to83 : List (List LPEntry) :=
  [
    [
      ⟨6010130, false, [(0, 90507192), (1, 759954802)], 1⟩,
      ⟨8713532, false, [(1, 156743665), (2, 742786015)], 1⟩,
      ⟨12149304, false, [(2, 525943440), (3, 467178582)], 1⟩,
      ⟨17335114, false, [(3, 615198397), (4, 408607466)], 1⟩,
      ⟨24500883, false, [(4, 867872127), (5, 225329015)], 1⟩,
      ⟨35341648, false, [(5, 1075295530), (6, 68173787)], 1⟩,
      ⟨61126182, false, [(6, 1170369290), (7, 10613703)], 1⟩, ⟨135560010, false, [(7, 1195796829)], 326⟩
    ]
  ]

private theorem valid82to83 : DualRows 82 83 :=
  DualRows.of_chunk rows82to83 rfl (by decide +kernel)

private noncomputable def rows83to84 : List (List LPEntry) :=
  [
    [
      ⟨5734395, false, [(0, 90500309), (1, 759954802)], 1⟩,
      ⟨8314584, false, [(1, 156728164), (2, 742792373)], 1⟩,
      ⟨11594218, false, [(2, 525923621), (3, 467188141)], 1⟩,
      ⟨16545575, false, [(3, 615170124), (4, 408623626)], 1⟩,
      ⟨23388722, false, [(4, 867845837), (5, 225344147)], 1⟩,
      ⟨33746090, false, [(5, 1075279310), (6, 68181293)], 1⟩,
      ⟨58400864, false, [(6, 1170362981), (7, 10615983)], 1⟩, ⟨129723745, false, [(7, 1195796825)], 326⟩
    ]
  ]

private theorem valid83to84 : DualRows 83 84 :=
  DualRows.of_chunk rows83to84 rfl (by decide +kernel)

private noncomputable def rows84to85 : List (List LPEntry) :=
  [
    [
      ⟨5471776, false, [(0, 90493753), (1, 759954802)], 1⟩,
      ⟨7934554, false, [(1, 156713399), (2, 742798430)], 1⟩,
      ⟨11065366, false, [(2, 525904740), (3, 467197249)], 1⟩,
      ⟨15793153, false, [(3, 615143181), (4, 408639026)], 1⟩,
      ⟨22328534, false, [(4, 867820775), (5, 225358572)], 1⟩,
      ⟨32224356, false, [(5, 1075263842), (6, 68188452)], 1⟩,
      ⟨55798764, false, [(6, 1170356958), (7, 10618160)], 1⟩, ⟨124138861, false, [(7, 1195796822)], 326⟩
    ]
  ]

private theorem valid84to85 : DualRows 84 85 :=
  DualRows.of_chunk rows84to85 rfl (by decide +kernel)

private noncomputable def rows85to86 : List (List LPEntry) :=
  [
    [
      ⟨5221616, false, [(0, 90487509), (1, 759954802)], 1⟩,
      ⟨7572497, false, [(1, 156699332), (2, 742804201)], 1⟩,
      ⟨10561440, false, [(2, 525886748), (3, 467205927)], 1⟩,
      ⟨15076008, false, [(3, 615117500), (4, 408653704)], 1⟩,
      ⟨21317764, false, [(4, 867796882), (5, 225372325)], 1⟩,
      ⟨30772881, false, [(5, 1075249087), (6, 68195280)], 1⟩,
      ⟨53314210, false, [(6, 1170351206), (7, 10620239)], 1⟩, ⟨118794530, false, [(7, 1195796819)], 326⟩
    ]
  ]

private theorem valid85to86 : DualRows 85 86 :=
  DualRows.of_chunk rows85to86 rfl (by decide +kernel)

private noncomputable def rows86to87 : List (List LPEntry) :=
  [
    [
      ⟨4983293, false, [(0, 90481559), (1, 759954802)], 1⟩,
      ⟨7227516, false, [(1, 156685928), (2, 742809699)], 1⟩,
      ⟨10081199, false, [(2, 525869601), (3, 467214198)], 1⟩,
      ⟨14392398, false, [(3, 615093020), (4, 408667696)], 1⟩,
      ⟨20353993, false, [(4, 867774100), (5, 225385439)], 1⟩,
      ⟨29388287, false, [(5, 1075235012), (6, 68201794)], 1⟩,
      ⟨50941798, false, [(6, 1170345715), (7, 10622224)], 1⟩, ⟨113680391, false, [(7, 1195796816)], 326⟩
    ]
  ]

private theorem valid86to87 : DualRows 86 87 :=
  DualRows.of_chunk rows86to87 rfl (by decide +kernel)

private noncomputable def rows87to88 : List (List LPEntry) :=
  [
    [
      ⟨4756214, false, [(0, 90475891), (1, 759954802)], 1⟩,
      ⟨6898760, false, [(1, 156673155), (2, 742814939)], 1⟩,
      ⟨9623470, false, [(2, 525853259), (3, 467222080)], 1⟩,
      ⟨13740672, false, [(3, 615069682), (4, 408681035)], 1⟩,
      ⟨19434933, false, [(4, 867752374), (5, 225397944)], 1⟩,
      ⟨28067370, false, [(5, 1075221585), (6, 68208008)], 1⟩,
      ⟨48676377, false, [(6, 1170340470), (7, 10624120)], 1⟩, ⟨108786530, false, [(7, 1195796813)], 326⟩
    ]
  ]

private theorem valid87to88 : DualRows 87 88 :=
  DualRows.of_chunk rows87to88 rfl (by decide +kernel)

private noncomputable def rows88to89 : List (List LPEntry) :=
  [
    [
      ⟨4539820, false, [(0, 90470489), (1, 759954802)], 1⟩,
      ⟨6585424, false, [(1, 156660981), (2, 742819933)], 1⟩,
      ⟨9187141, false, [(2, 525837681), (3, 467229595)], 1⟩,
      ⟨13119269, false, [(3, 615047430), (4, 408693754)], 1⟩,
      ⟨18558413, false, [(4, 867731655), (5, 225409870)], 1⟩,
      ⟨26807093, false, [(5, 1075208773), (6, 68213936)], 1⟩,
      ⟨46513037, false, [(6, 1170335463), (7, 10625930)], 1⟩, ⟨104103435, true, [], 0⟩
    ]
  ]

private theorem valid88to89 : DualRows 88 89 :=
  DualRows.of_chunk rows88to89 rfl (by decide +kernel)

private noncomputable def rows89to90 : List (List LPEntry) :=
  [
    [
      ⟨4333580, false, [(0, 90465341), (1, 759954802)], 1⟩,
      ⟨6286746, false, [(1, 156649376), (2, 742824693)], 1⟩,
      ⟨8771160, false, [(2, 525822829), (3, 467236758)], 1⟩,
      ⟨12526710, false, [(3, 615026211), (4, 408705882)], 1⟩,
      ⟨17722380, false, [(4, 867711892), (5, 225421245)], 1⟩,
      ⟨25604571, false, [(5, 1075196549), (6, 68219593)], 1⟩,
      ⟨44447100, false, [(6, 1170330680), (7, 10627659)], 1⟩, ⟨99621940, true, [], 0⟩
    ]
  ]

private theorem valid89to90 : DualRows 89 90 :=
  DualRows.of_chunk rows89to90 rfl (by decide +kernel)

private noncomputable def rows90to91 : List (List LPEntry) :=
  [
    [
      ⟨4136992, false, [(0, 90460434), (1, 759954802)], 1⟩,
      ⟨6002005, false, [(1, 156638313), (2, 742829231)], 1⟩,
      ⟨8374531, false, [(2, 525808668), (3, 467243589)], 1⟩,
      ⟨11961595, false, [(3, 615005974), (4, 408717448)], 1⟩,
      ⟨16924885, false, [(4, 867693040), (5, 225432096)], 1⟩,
      ⟨24457068, false, [(5, 1075184885), (6, 68224992)], 1⟩,
      ⟨42474105, false, [(6, 1170326113), (7, 10629310)], 1⟩, ⟨95333366, true, [], 0⟩
    ]
  ]

private theorem valid90to91 : DualRows 90 91 :=
  DualRows.of_chunk rows90to91 rfl (by decide +kernel)

private noncomputable def rows91to92 : List (List LPEntry) :=
  [
    [
      ⟨3949580, false, [(0, 90455756), (1, 759954802)], 1⟩,
      ⟨5730518, false, [(1, 156627765), (2, 742833558)], 1⟩,
      ⟨7996310, false, [(2, 525795164), (3, 467250102)], 1⟩,
      ⟨11422597, false, [(3, 614986673), (4, 408728480)], 1⟩,
      ⟨16164082, false, [(4, 867675056), (5, 225442448)], 1⟩,
      ⟨23361985, false, [(5, 1075173753), (6, 68230143)], 1⟩,
      ⟨40589800, false, [(6, 1170321751), (7, 10630886)], 1⟩, ⟨91229409, true, [], 0⟩
    ]
  ]

private theorem valid91to92 : DualRows 91 92 :=
  DualRows.of_chunk rows91to92 rfl (by decide +kernel)

private noncomputable def rows92to93 : List (List LPEntry) :=
  [
    [
      ⟨3770896, false, [(0, 90451296), (1, 759954802)], 1⟩,
      ⟨5471637, false, [(1, 156617707), (2, 742837684)], 1⟩,
      ⟨7635604, false, [(2, 525782285), (3, 467256314)], 1⟩,
      ⟨10908458, false, [(3, 614968262), (4, 408739003)], 1⟩,
      ⟨15438218, false, [(4, 867657897), (5, 225452324)], 1⟩,
      ⟨22316852, false, [(5, 1075163129), (6, 68235060)], 1⟩,
      ⟨38790131, false, [(6, 1170317585), (7, 10632392)], 1⟩, ⟨87302121, true, [], 0⟩
    ]
  ]

private theorem valid92to93 : DualRows 92 93 :=
  DualRows.of_chunk rows92to93 rfl (by decide +kernel)

private noncomputable def rows93to94 : List (List LPEntry) :=
  [
    [
      ⟨3600511, false, [(0, 90447042), (1, 759954802)], 1⟩,
      ⟨5224751, false, [(1, 156608115), (2, 742841619)], 1⟩,
      ⟨7291566, false, [(2, 525770002), (3, 467262239)], 1⟩,
      ⟨10417985, false, [(3, 614950698), (4, 408749042)], 1⟩,
      ⟨14745630, false, [(4, 867641525), (5, 225461748)], 1⟩,
      ⟨21319323, false, [(5, 1075152989), (6, 68239753)], 1⟩,
      ⟨37071234, false, [(6, 1170313606), (7, 10633831)], 1⟩, ⟨83543897, true, [], 0⟩
    ]
  ]

private theorem valid93to94 : DualRows 93 94 :=
  DualRows.of_chunk rows93to94 rfl (by decide +kernel)

theorem cert_lp_shard3_rows : DualRows 73 94 :=
  (DualRows.join (DualRows.join (DualRows.join (DualRows.join valid73to74 valid74to75) (DualRows.join valid75to76 (DualRows.join valid76to77 valid77to78))) (DualRows.join (DualRows.join valid78to79 valid79to80) (DualRows.join valid80to81 (DualRows.join valid81to82 valid82to83)))) (DualRows.join (DualRows.join (DualRows.join valid83to84 valid84to85) (DualRows.join valid85to86 (DualRows.join valid86to87 valid87to88))) (DualRows.join (DualRows.join valid88to89 (DualRows.join valid89to90 valid90to91)) (DualRows.join valid91to92 (DualRows.join valid92to93 valid93to94)))))

end Av1324C30aLB
