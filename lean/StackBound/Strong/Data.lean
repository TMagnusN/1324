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

@[expose] public section
namespace StackBound.Strong

def block : Packing where
  base := 5192296858534827628530496329220096
  bound := 1208925819614629174706176
  data := fun b s i => if b then (if (s / 8) < 24 then (if (s / 8) < 12 then (if (s / 8) < 6 then (if (s / 8) < 3 then (if (s / 8) < 1 then rows00 (s*80+i) else (if (s / 8) < 2 then rows01 (s*80+i) else rows02 (s*80+i))) else (if (s / 8) < 4 then rows03 (s*80+i) else (if (s / 8) < 5 then rows04 (s*80+i) else rows05 (s*80+i)))) else (if (s / 8) < 9 then (if (s / 8) < 7 then rows06 (s*80+i) else (if (s / 8) < 8 then rows07 (s*80+i) else rows08 (s*80+i))) else (if (s / 8) < 10 then rows09 (s*80+i) else (if (s / 8) < 11 then rows10 (s*80+i) else rows11 (s*80+i))))) else (if (s / 8) < 18 then (if (s / 8) < 15 then (if (s / 8) < 13 then rows12 (s*80+i) else (if (s / 8) < 14 then rows13 (s*80+i) else rows14 (s*80+i))) else (if (s / 8) < 16 then rows15 (s*80+i) else (if (s / 8) < 17 then rows16 (s*80+i) else rows17 (s*80+i)))) else (if (s / 8) < 21 then (if (s / 8) < 19 then rows18 (s*80+i) else (if (s / 8) < 20 then rows19 (s*80+i) else rows20 (s*80+i))) else (if (s / 8) < 22 then rows21 (s*80+i) else (if (s / 8) < 23 then rows22 (s*80+i) else rows23 (s*80+i)))))) else (if (s / 8) < 36 then (if (s / 8) < 30 then (if (s / 8) < 27 then (if (s / 8) < 25 then rows24 (s*80+i) else (if (s / 8) < 26 then rows25 (s*80+i) else rows26 (s*80+i))) else (if (s / 8) < 28 then rows27 (s*80+i) else (if (s / 8) < 29 then rows28 (s*80+i) else rows29 (s*80+i)))) else (if (s / 8) < 33 then (if (s / 8) < 31 then rows30 (s*80+i) else (if (s / 8) < 32 then rows31 (s*80+i) else rows32 (s*80+i))) else (if (s / 8) < 34 then rows33 (s*80+i) else (if (s / 8) < 35 then rows34 (s*80+i) else rows35 (s*80+i))))) else (if (s / 8) < 42 then (if (s / 8) < 39 then (if (s / 8) < 37 then rows36 (s*80+i) else (if (s / 8) < 38 then rows37 (s*80+i) else rows38 (s*80+i))) else (if (s / 8) < 40 then rows39 (s*80+i) else (if (s / 8) < 41 then rows40 (s*80+i) else rows41 (s*80+i)))) else (if (s / 8) < 45 then (if (s / 8) < 43 then rows42 (s*80+i) else (if (s / 8) < 44 then rows43 (s*80+i) else rows44 (s*80+i))) else (if (s / 8) < 46 then rows45 (s*80+i) else (if (s / 8) < 47 then rows46 (s*80+i) else rows47 (s*80+i))))))) else (if (s / 8) < 24 then (if (s / 8) < 12 then (if (s / 8) < 6 then (if (s / 8) < 3 then (if (s / 8) < 1 then cols00 (s*80+i) else (if (s / 8) < 2 then cols01 (s*80+i) else cols02 (s*80+i))) else (if (s / 8) < 4 then cols03 (s*80+i) else (if (s / 8) < 5 then cols04 (s*80+i) else cols05 (s*80+i)))) else (if (s / 8) < 9 then (if (s / 8) < 7 then cols06 (s*80+i) else (if (s / 8) < 8 then cols07 (s*80+i) else cols08 (s*80+i))) else (if (s / 8) < 10 then cols09 (s*80+i) else (if (s / 8) < 11 then cols10 (s*80+i) else cols11 (s*80+i))))) else (if (s / 8) < 18 then (if (s / 8) < 15 then (if (s / 8) < 13 then cols12 (s*80+i) else (if (s / 8) < 14 then cols13 (s*80+i) else cols14 (s*80+i))) else (if (s / 8) < 16 then cols15 (s*80+i) else (if (s / 8) < 17 then cols16 (s*80+i) else cols17 (s*80+i)))) else (if (s / 8) < 21 then (if (s / 8) < 19 then cols18 (s*80+i) else (if (s / 8) < 20 then cols19 (s*80+i) else cols20 (s*80+i))) else (if (s / 8) < 22 then cols21 (s*80+i) else (if (s / 8) < 23 then cols22 (s*80+i) else cols23 (s*80+i)))))) else (if (s / 8) < 36 then (if (s / 8) < 30 then (if (s / 8) < 27 then (if (s / 8) < 25 then cols24 (s*80+i) else (if (s / 8) < 26 then cols25 (s*80+i) else cols26 (s*80+i))) else (if (s / 8) < 28 then cols27 (s*80+i) else (if (s / 8) < 29 then cols28 (s*80+i) else cols29 (s*80+i)))) else (if (s / 8) < 33 then (if (s / 8) < 31 then cols30 (s*80+i) else (if (s / 8) < 32 then cols31 (s*80+i) else cols32 (s*80+i))) else (if (s / 8) < 34 then cols33 (s*80+i) else (if (s / 8) < 35 then cols34 (s*80+i) else cols35 (s*80+i))))) else (if (s / 8) < 42 then (if (s / 8) < 39 then (if (s / 8) < 37 then cols36 (s*80+i) else (if (s / 8) < 38 then cols37 (s*80+i) else cols38 (s*80+i))) else (if (s / 8) < 40 then cols39 (s*80+i) else (if (s / 8) < 41 then cols40 (s*80+i) else cols41 (s*80+i)))) else (if (s / 8) < 45 then (if (s / 8) < 43 then cols42 (s*80+i) else (if (s / 8) < 44 then cols43 (s*80+i) else cols44 (s*80+i))) else (if (s / 8) < 46 then cols45 (s*80+i) else (if (s / 8) < 47 then cols46 (s*80+i) else cols47 (s*80+i)))))))

theorem sizes : Packing.config machine routes block = true := by decide +kernel

def check (s : Nat) := Packing.test machine routes block 6244981 500000 s
end StackBound.Strong
