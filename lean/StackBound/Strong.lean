module

public import StackBound.Packed
public import StackBound.Strong.Part000
public import StackBound.Strong.Part001
public import StackBound.Strong.Part002
public import StackBound.Strong.Part003
public import StackBound.Strong.Part004
public import StackBound.Strong.Part005
public import StackBound.Strong.Part006
public import StackBound.Strong.Part007
public import StackBound.Strong.Part008
public import StackBound.Strong.Part009
public import StackBound.Strong.Part010
public import StackBound.Strong.Part011
public import StackBound.Strong.Part012
public import StackBound.Strong.Part013
public import StackBound.Strong.Part014
public import StackBound.Strong.Part015
public import StackBound.Strong.Part016
public import StackBound.Strong.Part017
public import StackBound.Strong.Part018
public import StackBound.Strong.Part019
public import StackBound.Strong.Part020
public import StackBound.Strong.Part021
public import StackBound.Strong.Part022
public import StackBound.Strong.Part023
public import StackBound.Strong.Part024
public import StackBound.Strong.Part025
public import StackBound.Strong.Part026
public import StackBound.Strong.Part027
public import StackBound.Strong.Part028
public import StackBound.Strong.Part029
public import StackBound.Strong.Part030
public import StackBound.Strong.Part031
public import StackBound.Strong.Part032
public import StackBound.Strong.Part033
public import StackBound.Strong.Part034
public import StackBound.Strong.Part035
public import StackBound.Strong.Part036
public import StackBound.Strong.Part037
public import StackBound.Strong.Part038
public import StackBound.Strong.Part039
public import StackBound.Strong.Part040
public import StackBound.Strong.Part041
public import StackBound.Strong.Part042
public import StackBound.Strong.Part043
public import StackBound.Strong.Part044
public import StackBound.Strong.Part045
public import StackBound.Strong.Part046
public import StackBound.Strong.Part047
public import StackBound.Strong.Part048
public import StackBound.Strong.Part049
public import StackBound.Strong.Part050
public import StackBound.Strong.Part051
public import StackBound.Strong.Part052
public import StackBound.Strong.Part053
public import StackBound.Strong.Part054
public import StackBound.Strong.Part055
public import StackBound.Strong.Part056
public import StackBound.Strong.Part057
public import StackBound.Strong.Part058
public import StackBound.Strong.Part059
public import StackBound.Strong.Part060
public import StackBound.Strong.Part061
public import StackBound.Strong.Part062
public import StackBound.Strong.Part063
public import StackBound.Strong.Part064
public import StackBound.Strong.Part065
public import StackBound.Strong.Part066
public import StackBound.Strong.Part067
public import StackBound.Strong.Part068
public import StackBound.Strong.Part069
public import StackBound.Strong.Part070
public import StackBound.Strong.Part071
public import StackBound.Strong.Part072
public import StackBound.Strong.Part073
public import StackBound.Strong.Part074
public import StackBound.Strong.Part075
public import StackBound.Strong.Part076
public import StackBound.Strong.Part077
public import StackBound.Strong.Part078
public import StackBound.Strong.Part079
public import StackBound.Strong.Part080
public import StackBound.Strong.Part081
public import StackBound.Strong.Part082
public import StackBound.Strong.Part083
public import StackBound.Strong.Part084
public import StackBound.Strong.Part085
public import StackBound.Strong.Part086
public import StackBound.Strong.Part087
public import StackBound.Strong.Part088
public import StackBound.Strong.Part089
public import StackBound.Strong.Part090
public import StackBound.Strong.Part091
public import StackBound.Strong.Part092
public import StackBound.Strong.Part093
public import StackBound.Strong.Part094
public import StackBound.Strong.Part095

@[expose] public section
namespace StackBound.Strong

theorem gathered : checkRows check 0 384 :=
  (@join check 0 192 192 (@join check 0 96 96 (@join check 0 48 48 (@join check 0 24 24 (@join check 0 12 12 (@join check 0 4 8 chunk0
  (@join check 4 4 4 chunk1
  chunk2))
  (@join check 12 4 8 chunk3
  (@join check 16 4 4 chunk4
  chunk5)))
  (@join check 24 12 12 (@join check 24 4 8 chunk6
  (@join check 28 4 4 chunk7
  chunk8))
  (@join check 36 4 8 chunk9
  (@join check 40 4 4 chunk10
  chunk11))))
  (@join check 48 24 24 (@join check 48 12 12 (@join check 48 4 8 chunk12
  (@join check 52 4 4 chunk13
  chunk14))
  (@join check 60 4 8 chunk15
  (@join check 64 4 4 chunk16
  chunk17)))
  (@join check 72 12 12 (@join check 72 4 8 chunk18
  (@join check 76 4 4 chunk19
  chunk20))
  (@join check 84 4 8 chunk21
  (@join check 88 4 4 chunk22
  chunk23)))))
  (@join check 96 48 48 (@join check 96 24 24 (@join check 96 12 12 (@join check 96 4 8 chunk24
  (@join check 100 4 4 chunk25
  chunk26))
  (@join check 108 4 8 chunk27
  (@join check 112 4 4 chunk28
  chunk29)))
  (@join check 120 12 12 (@join check 120 4 8 chunk30
  (@join check 124 4 4 chunk31
  chunk32))
  (@join check 132 4 8 chunk33
  (@join check 136 4 4 chunk34
  chunk35))))
  (@join check 144 24 24 (@join check 144 12 12 (@join check 144 4 8 chunk36
  (@join check 148 4 4 chunk37
  chunk38))
  (@join check 156 4 8 chunk39
  (@join check 160 4 4 chunk40
  chunk41)))
  (@join check 168 12 12 (@join check 168 4 8 chunk42
  (@join check 172 4 4 chunk43
  chunk44))
  (@join check 180 4 8 chunk45
  (@join check 184 4 4 chunk46
  chunk47))))))
  (@join check 192 96 96 (@join check 192 48 48 (@join check 192 24 24 (@join check 192 12 12 (@join check 192 4 8 chunk48
  (@join check 196 4 4 chunk49
  chunk50))
  (@join check 204 4 8 chunk51
  (@join check 208 4 4 chunk52
  chunk53)))
  (@join check 216 12 12 (@join check 216 4 8 chunk54
  (@join check 220 4 4 chunk55
  chunk56))
  (@join check 228 4 8 chunk57
  (@join check 232 4 4 chunk58
  chunk59))))
  (@join check 240 24 24 (@join check 240 12 12 (@join check 240 4 8 chunk60
  (@join check 244 4 4 chunk61
  chunk62))
  (@join check 252 4 8 chunk63
  (@join check 256 4 4 chunk64
  chunk65)))
  (@join check 264 12 12 (@join check 264 4 8 chunk66
  (@join check 268 4 4 chunk67
  chunk68))
  (@join check 276 4 8 chunk69
  (@join check 280 4 4 chunk70
  chunk71)))))
  (@join check 288 48 48 (@join check 288 24 24 (@join check 288 12 12 (@join check 288 4 8 chunk72
  (@join check 292 4 4 chunk73
  chunk74))
  (@join check 300 4 8 chunk75
  (@join check 304 4 4 chunk76
  chunk77)))
  (@join check 312 12 12 (@join check 312 4 8 chunk78
  (@join check 316 4 4 chunk79
  chunk80))
  (@join check 324 4 8 chunk81
  (@join check 328 4 4 chunk82
  chunk83))))
  (@join check 336 24 24 (@join check 336 12 12 (@join check 336 4 8 chunk84
  (@join check 340 4 4 chunk85
  chunk86))
  (@join check 348 4 8 chunk87
  (@join check 352 4 4 chunk88
  chunk89)))
  (@join check 360 12 12 (@join check 360 4 8 chunk90
  (@join check 364 4 4 chunk91
  chunk92))
  (@join check 372 4 8 chunk93
  (@join check 376 4 4 chunk94
  chunk95)))))))

theorem verified : Verified machine block.vector 6244981 500000 := by
  apply Packing.sound legal sizes (by decide) (by decide)
  rw [List.range_eq_range']
  exact gathered

end StackBound.Strong
