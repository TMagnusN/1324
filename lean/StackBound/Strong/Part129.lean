module

public import StackBound.Strong.Data
public import StackBound.Strong.Part125
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row516 : checkRows check 516 1 := by
  unfold checkRows
  decide +kernel
theorem row517 : checkRows check 517 1 := by
  unfold checkRows
  decide +kernel
theorem row518 : checkRows check 518 1 := by
  unfold checkRows
  decide +kernel
theorem row519 : checkRows check 519 1 := by
  unfold checkRows
  decide +kernel

theorem chunk129 : checkRows check 516 4 :=
  (@join check 516 2 2 (@join check 516 1 1 row516
  row517)
  (@join check 518 1 1 row518
  row519))

end StackBound.Strong
