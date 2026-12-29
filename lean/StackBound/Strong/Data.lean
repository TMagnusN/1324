module

public import StackBound.Strong.Automaton
public import StackBound.Strong.Values00
public import StackBound.Strong.Values01
public import StackBound.Strong.Values02
public import StackBound.Strong.Values03
public import StackBound.Strong.Values04
public import StackBound.Strong.Values05
public import StackBound.Strong.Values06
public import StackBound.Strong.Values07
public import StackBound.Strong.Values08
public import StackBound.Strong.Values09
public import StackBound.Strong.Values10
public import StackBound.Strong.Values11
public import StackBound.Strong.Values12
public import StackBound.Strong.Values13
public import StackBound.Strong.Values14
public import StackBound.Strong.Values15
public import StackBound.Strong.Values16
public import StackBound.Strong.Values17
public import StackBound.Strong.Values18
public import StackBound.Strong.Values19
public import StackBound.Strong.Values20
public import StackBound.Strong.Values21
public import StackBound.Strong.Values22
public import StackBound.Strong.Values23
public import StackBound.Strong.Values24
public import StackBound.Strong.Values25
public import StackBound.Strong.Values26
public import StackBound.Strong.Values27
public import StackBound.Strong.Values28
public import StackBound.Strong.Values29
public import StackBound.Strong.Values30
public import StackBound.Strong.Values31
public import StackBound.Strong.Values32
public import StackBound.Strong.Values33
public import StackBound.Strong.Values34
public import StackBound.Strong.Values35
public import StackBound.Strong.Values36
public import StackBound.Strong.Values37
public import StackBound.Strong.Values38
public import StackBound.Strong.Values39
public import StackBound.Strong.Values40
public import StackBound.Strong.Values41
public import StackBound.Strong.Values42
public import StackBound.Strong.Values43
public import StackBound.Strong.Values44
public import StackBound.Strong.Values45
public import StackBound.Strong.Values46
public import StackBound.Strong.Values47
public import StackBound.Strong.Values48
public import StackBound.Strong.Values49
public import StackBound.Strong.Values50
public import StackBound.Strong.Values51
public import StackBound.Strong.Values52
public import StackBound.Strong.Values53
public import StackBound.Strong.Values54
public import StackBound.Strong.Values55
public import StackBound.Strong.Values56
public import StackBound.Strong.Values57
public import StackBound.Strong.Values58
public import StackBound.Strong.Values59
public import StackBound.Strong.Values60
public import StackBound.Strong.Values61
public import StackBound.Strong.Values62
public import StackBound.Strong.Values63
public import StackBound.Strong.Values64
public import StackBound.Strong.Values65
public import StackBound.Strong.Values66
public import StackBound.Strong.Values67
public import StackBound.Strong.Values68
public import StackBound.Strong.Values69
public import StackBound.Strong.Values70
public import StackBound.Strong.Values71
public import StackBound.Strong.Values72
public import StackBound.Strong.Values73
public import StackBound.Strong.Values74
public import StackBound.Strong.Values75
public import StackBound.Strong.Values76
public import StackBound.Strong.Values77
public import StackBound.Strong.Values78
public import StackBound.Strong.Values79
public import StackBound.Strong.Values80
public import StackBound.Strong.Values81
public import StackBound.Strong.Values82
public import StackBound.Strong.Values83
public import StackBound.Strong.Values84
public import StackBound.Strong.Values85
public import StackBound.Strong.Values86
public import StackBound.Strong.Values87
public import StackBound.Strong.Values88
public import StackBound.Strong.Values89
public import StackBound.Strong.Values90
public import StackBound.Strong.Values91
public import StackBound.Strong.Values92
public import StackBound.Strong.Values93
public import StackBound.Strong.Values94
public import StackBound.Strong.Values95

@[expose] public section
namespace StackBound.Strong

def block : Packing where
  base := 5192296858534827628530496329220096
  bound := 1208925819614629174706176
  data := fun b s i => if b then (if (s / 8) < 48 then (if (s / 8) < 24 then (if (s / 8) < 12 then (if (s / 8) < 6 then (if (s / 8) < 3 then (if (s / 8) < 1 then rows00 (s*80+i) else (if (s / 8) < 2 then rows01 (s*80+i) else rows02 (s*80+i))) else (if (s / 8) < 4 then rows03 (s*80+i) else (if (s / 8) < 5 then rows04 (s*80+i) else rows05 (s*80+i)))) else (if (s / 8) < 9 then (if (s / 8) < 7 then rows06 (s*80+i) else (if (s / 8) < 8 then rows07 (s*80+i) else rows08 (s*80+i))) else (if (s / 8) < 10 then rows09 (s*80+i) else (if (s / 8) < 11 then rows10 (s*80+i) else rows11 (s*80+i))))) else (if (s / 8) < 18 then (if (s / 8) < 15 then (if (s / 8) < 13 then rows12 (s*80+i) else (if (s / 8) < 14 then rows13 (s*80+i) else rows14 (s*80+i))) else (if (s / 8) < 16 then rows15 (s*80+i) else (if (s / 8) < 17 then rows16 (s*80+i) else rows17 (s*80+i)))) else (if (s / 8) < 21 then (if (s / 8) < 19 then rows18 (s*80+i) else (if (s / 8) < 20 then rows19 (s*80+i) else rows20 (s*80+i))) else (if (s / 8) < 22 then rows21 (s*80+i) else (if (s / 8) < 23 then rows22 (s*80+i) else rows23 (s*80+i)))))) else (if (s / 8) < 36 then (if (s / 8) < 30 then (if (s / 8) < 27 then (if (s / 8) < 25 then rows24 (s*80+i) else (if (s / 8) < 26 then rows25 (s*80+i) else rows26 (s*80+i))) else (if (s / 8) < 28 then rows27 (s*80+i) else (if (s / 8) < 29 then rows28 (s*80+i) else rows29 (s*80+i)))) else (if (s / 8) < 33 then (if (s / 8) < 31 then rows30 (s*80+i) else (if (s / 8) < 32 then rows31 (s*80+i) else rows32 (s*80+i))) else (if (s / 8) < 34 then rows33 (s*80+i) else (if (s / 8) < 35 then rows34 (s*80+i) else rows35 (s*80+i))))) else (if (s / 8) < 42 then (if (s / 8) < 39 then (if (s / 8) < 37 then rows36 (s*80+i) else (if (s / 8) < 38 then rows37 (s*80+i) else rows38 (s*80+i))) else (if (s / 8) < 40 then rows39 (s*80+i) else (if (s / 8) < 41 then rows40 (s*80+i) else rows41 (s*80+i)))) else (if (s / 8) < 45 then (if (s / 8) < 43 then rows42 (s*80+i) else (if (s / 8) < 44 then rows43 (s*80+i) else rows44 (s*80+i))) else (if (s / 8) < 46 then rows45 (s*80+i) else (if (s / 8) < 47 then rows46 (s*80+i) else rows47 (s*80+i))))))) else (if (s / 8) < 72 then (if (s / 8) < 60 then (if (s / 8) < 54 then (if (s / 8) < 51 then (if (s / 8) < 49 then rows48 (s*80+i) else (if (s / 8) < 50 then rows49 (s*80+i) else rows50 (s*80+i))) else (if (s / 8) < 52 then rows51 (s*80+i) else (if (s / 8) < 53 then rows52 (s*80+i) else rows53 (s*80+i)))) else (if (s / 8) < 57 then (if (s / 8) < 55 then rows54 (s*80+i) else (if (s / 8) < 56 then rows55 (s*80+i) else rows56 (s*80+i))) else (if (s / 8) < 58 then rows57 (s*80+i) else (if (s / 8) < 59 then rows58 (s*80+i) else rows59 (s*80+i))))) else (if (s / 8) < 66 then (if (s / 8) < 63 then (if (s / 8) < 61 then rows60 (s*80+i) else (if (s / 8) < 62 then rows61 (s*80+i) else rows62 (s*80+i))) else (if (s / 8) < 64 then rows63 (s*80+i) else (if (s / 8) < 65 then rows64 (s*80+i) else rows65 (s*80+i)))) else (if (s / 8) < 69 then (if (s / 8) < 67 then rows66 (s*80+i) else (if (s / 8) < 68 then rows67 (s*80+i) else rows68 (s*80+i))) else (if (s / 8) < 70 then rows69 (s*80+i) else (if (s / 8) < 71 then rows70 (s*80+i) else rows71 (s*80+i)))))) else (if (s / 8) < 84 then (if (s / 8) < 78 then (if (s / 8) < 75 then (if (s / 8) < 73 then rows72 (s*80+i) else (if (s / 8) < 74 then rows73 (s*80+i) else rows74 (s*80+i))) else (if (s / 8) < 76 then rows75 (s*80+i) else (if (s / 8) < 77 then rows76 (s*80+i) else rows77 (s*80+i)))) else (if (s / 8) < 81 then (if (s / 8) < 79 then rows78 (s*80+i) else (if (s / 8) < 80 then rows79 (s*80+i) else rows80 (s*80+i))) else (if (s / 8) < 82 then rows81 (s*80+i) else (if (s / 8) < 83 then rows82 (s*80+i) else rows83 (s*80+i))))) else (if (s / 8) < 90 then (if (s / 8) < 87 then (if (s / 8) < 85 then rows84 (s*80+i) else (if (s / 8) < 86 then rows85 (s*80+i) else rows86 (s*80+i))) else (if (s / 8) < 88 then rows87 (s*80+i) else (if (s / 8) < 89 then rows88 (s*80+i) else rows89 (s*80+i)))) else (if (s / 8) < 93 then (if (s / 8) < 91 then rows90 (s*80+i) else (if (s / 8) < 92 then rows91 (s*80+i) else rows92 (s*80+i))) else (if (s / 8) < 94 then rows93 (s*80+i) else (if (s / 8) < 95 then rows94 (s*80+i) else rows95 (s*80+i)))))))) else (if (s / 8) < 48 then (if (s / 8) < 24 then (if (s / 8) < 12 then (if (s / 8) < 6 then (if (s / 8) < 3 then (if (s / 8) < 1 then cols00 (s*80+i) else (if (s / 8) < 2 then cols01 (s*80+i) else cols02 (s*80+i))) else (if (s / 8) < 4 then cols03 (s*80+i) else (if (s / 8) < 5 then cols04 (s*80+i) else cols05 (s*80+i)))) else (if (s / 8) < 9 then (if (s / 8) < 7 then cols06 (s*80+i) else (if (s / 8) < 8 then cols07 (s*80+i) else cols08 (s*80+i))) else (if (s / 8) < 10 then cols09 (s*80+i) else (if (s / 8) < 11 then cols10 (s*80+i) else cols11 (s*80+i))))) else (if (s / 8) < 18 then (if (s / 8) < 15 then (if (s / 8) < 13 then cols12 (s*80+i) else (if (s / 8) < 14 then cols13 (s*80+i) else cols14 (s*80+i))) else (if (s / 8) < 16 then cols15 (s*80+i) else (if (s / 8) < 17 then cols16 (s*80+i) else cols17 (s*80+i)))) else (if (s / 8) < 21 then (if (s / 8) < 19 then cols18 (s*80+i) else (if (s / 8) < 20 then cols19 (s*80+i) else cols20 (s*80+i))) else (if (s / 8) < 22 then cols21 (s*80+i) else (if (s / 8) < 23 then cols22 (s*80+i) else cols23 (s*80+i)))))) else (if (s / 8) < 36 then (if (s / 8) < 30 then (if (s / 8) < 27 then (if (s / 8) < 25 then cols24 (s*80+i) else (if (s / 8) < 26 then cols25 (s*80+i) else cols26 (s*80+i))) else (if (s / 8) < 28 then cols27 (s*80+i) else (if (s / 8) < 29 then cols28 (s*80+i) else cols29 (s*80+i)))) else (if (s / 8) < 33 then (if (s / 8) < 31 then cols30 (s*80+i) else (if (s / 8) < 32 then cols31 (s*80+i) else cols32 (s*80+i))) else (if (s / 8) < 34 then cols33 (s*80+i) else (if (s / 8) < 35 then cols34 (s*80+i) else cols35 (s*80+i))))) else (if (s / 8) < 42 then (if (s / 8) < 39 then (if (s / 8) < 37 then cols36 (s*80+i) else (if (s / 8) < 38 then cols37 (s*80+i) else cols38 (s*80+i))) else (if (s / 8) < 40 then cols39 (s*80+i) else (if (s / 8) < 41 then cols40 (s*80+i) else cols41 (s*80+i)))) else (if (s / 8) < 45 then (if (s / 8) < 43 then cols42 (s*80+i) else (if (s / 8) < 44 then cols43 (s*80+i) else cols44 (s*80+i))) else (if (s / 8) < 46 then cols45 (s*80+i) else (if (s / 8) < 47 then cols46 (s*80+i) else cols47 (s*80+i))))))) else (if (s / 8) < 72 then (if (s / 8) < 60 then (if (s / 8) < 54 then (if (s / 8) < 51 then (if (s / 8) < 49 then cols48 (s*80+i) else (if (s / 8) < 50 then cols49 (s*80+i) else cols50 (s*80+i))) else (if (s / 8) < 52 then cols51 (s*80+i) else (if (s / 8) < 53 then cols52 (s*80+i) else cols53 (s*80+i)))) else (if (s / 8) < 57 then (if (s / 8) < 55 then cols54 (s*80+i) else (if (s / 8) < 56 then cols55 (s*80+i) else cols56 (s*80+i))) else (if (s / 8) < 58 then cols57 (s*80+i) else (if (s / 8) < 59 then cols58 (s*80+i) else cols59 (s*80+i))))) else (if (s / 8) < 66 then (if (s / 8) < 63 then (if (s / 8) < 61 then cols60 (s*80+i) else (if (s / 8) < 62 then cols61 (s*80+i) else cols62 (s*80+i))) else (if (s / 8) < 64 then cols63 (s*80+i) else (if (s / 8) < 65 then cols64 (s*80+i) else cols65 (s*80+i)))) else (if (s / 8) < 69 then (if (s / 8) < 67 then cols66 (s*80+i) else (if (s / 8) < 68 then cols67 (s*80+i) else cols68 (s*80+i))) else (if (s / 8) < 70 then cols69 (s*80+i) else (if (s / 8) < 71 then cols70 (s*80+i) else cols71 (s*80+i)))))) else (if (s / 8) < 84 then (if (s / 8) < 78 then (if (s / 8) < 75 then (if (s / 8) < 73 then cols72 (s*80+i) else (if (s / 8) < 74 then cols73 (s*80+i) else cols74 (s*80+i))) else (if (s / 8) < 76 then cols75 (s*80+i) else (if (s / 8) < 77 then cols76 (s*80+i) else cols77 (s*80+i)))) else (if (s / 8) < 81 then (if (s / 8) < 79 then cols78 (s*80+i) else (if (s / 8) < 80 then cols79 (s*80+i) else cols80 (s*80+i))) else (if (s / 8) < 82 then cols81 (s*80+i) else (if (s / 8) < 83 then cols82 (s*80+i) else cols83 (s*80+i))))) else (if (s / 8) < 90 then (if (s / 8) < 87 then (if (s / 8) < 85 then cols84 (s*80+i) else (if (s / 8) < 86 then cols85 (s*80+i) else cols86 (s*80+i))) else (if (s / 8) < 88 then cols87 (s*80+i) else (if (s / 8) < 89 then cols88 (s*80+i) else cols89 (s*80+i)))) else (if (s / 8) < 93 then (if (s / 8) < 91 then cols90 (s*80+i) else (if (s / 8) < 92 then cols91 (s*80+i) else cols92 (s*80+i))) else (if (s / 8) < 94 then cols93 (s*80+i) else (if (s / 8) < 95 then cols94 (s*80+i) else cols95 (s*80+i))))))))

theorem sizes : Packing.config machine routes block = true := by decide +kernel

def check (s : Nat) := Packing.test machine routes block 12477359 1000000 s
end StackBound.Strong
