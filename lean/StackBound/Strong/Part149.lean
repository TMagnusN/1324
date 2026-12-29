module

public import StackBound.Strong.Data
public import StackBound.Strong.Part145
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row596 : checkRows check 596 1 := by
  unfold checkRows
  decide +kernel
theorem row597 : checkRows check 597 1 := by
  unfold checkRows
  decide +kernel
theorem row598 : checkRows check 598 1 := by
  unfold checkRows
  decide +kernel
theorem row599 : checkRows check 599 1 := by
  unfold checkRows
  decide +kernel

theorem chunk149 : checkRows check 596 4 :=
  (@join check 596 2 2 (@join check 596 1 1 row596
  row597)
  (@join check 598 1 1 row598
  row599))

end StackBound.Strong
