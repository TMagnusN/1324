module

public import StackBound.Strong.Data
public import StackBound.Strong.Part116
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row480 : checkRows check 480 1 := by
  unfold checkRows
  decide +kernel
theorem row481 : checkRows check 481 1 := by
  unfold checkRows
  decide +kernel
theorem row482 : checkRows check 482 1 := by
  unfold checkRows
  decide +kernel
theorem row483 : checkRows check 483 1 := by
  unfold checkRows
  decide +kernel

theorem chunk120 : checkRows check 480 4 :=
  (@join check 480 2 2 (@join check 480 1 1 row480
  row481)
  (@join check 482 1 1 row482
  row483))

end StackBound.Strong
