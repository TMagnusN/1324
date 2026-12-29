module

public import StackBound.Strong.Data
public import StackBound.Strong.Part104
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row432 : checkRows check 432 1 := by
  unfold checkRows
  decide +kernel
theorem row433 : checkRows check 433 1 := by
  unfold checkRows
  decide +kernel
theorem row434 : checkRows check 434 1 := by
  unfold checkRows
  decide +kernel
theorem row435 : checkRows check 435 1 := by
  unfold checkRows
  decide +kernel

theorem chunk108 : checkRows check 432 4 :=
  (@join check 432 2 2 (@join check 432 1 1 row432
  row433)
  (@join check 434 1 1 row434
  row435))

end StackBound.Strong
