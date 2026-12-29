module

public import StackBound.Strong.Data
public import StackBound.Strong.Part110
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row456 : checkRows check 456 1 := by
  unfold checkRows
  decide +kernel
theorem row457 : checkRows check 457 1 := by
  unfold checkRows
  decide +kernel
theorem row458 : checkRows check 458 1 := by
  unfold checkRows
  decide +kernel
theorem row459 : checkRows check 459 1 := by
  unfold checkRows
  decide +kernel

theorem chunk114 : checkRows check 456 4 :=
  (@join check 456 2 2 (@join check 456 1 1 row456
  row457)
  (@join check 458 1 1 row458
  row459))

end StackBound.Strong
