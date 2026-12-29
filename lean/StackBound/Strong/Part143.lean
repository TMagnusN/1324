module

public import StackBound.Strong.Data
public import StackBound.Strong.Part139
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row572 : checkRows check 572 1 := by
  unfold checkRows
  decide +kernel
theorem row573 : checkRows check 573 1 := by
  unfold checkRows
  decide +kernel
theorem row574 : checkRows check 574 1 := by
  unfold checkRows
  decide +kernel
theorem row575 : checkRows check 575 1 := by
  unfold checkRows
  decide +kernel

theorem chunk143 : checkRows check 572 4 :=
  (@join check 572 2 2 (@join check 572 1 1 row572
  row573)
  (@join check 574 1 1 row574
  row575))

end StackBound.Strong
