module

public import StackBound.Strong.Data
public import StackBound.Strong.Part059
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row252 : checkRows check 252 1 := by
  unfold checkRows
  decide +kernel
theorem row253 : checkRows check 253 1 := by
  unfold checkRows
  decide +kernel
theorem row254 : checkRows check 254 1 := by
  unfold checkRows
  decide +kernel
theorem row255 : checkRows check 255 1 := by
  unfold checkRows
  decide +kernel

theorem chunk63 : checkRows check 252 4 :=
  (@join check 252 2 2 (@join check 252 1 1 row252
  row253)
  (@join check 254 1 1 row254
  row255))

end StackBound.Strong
