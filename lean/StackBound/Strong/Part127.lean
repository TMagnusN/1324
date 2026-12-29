module

public import StackBound.Strong.Data
public import StackBound.Strong.Part123
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row508 : checkRows check 508 1 := by
  unfold checkRows
  decide +kernel
theorem row509 : checkRows check 509 1 := by
  unfold checkRows
  decide +kernel
theorem row510 : checkRows check 510 1 := by
  unfold checkRows
  decide +kernel
theorem row511 : checkRows check 511 1 := by
  unfold checkRows
  decide +kernel

theorem chunk127 : checkRows check 508 4 :=
  (@join check 508 2 2 (@join check 508 1 1 row508
  row509)
  (@join check 510 1 1 row510
  row511))

end StackBound.Strong
