module

public import StackBound.Strong.Data
public import StackBound.Strong.Part132
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row544 : checkRows check 544 1 := by
  unfold checkRows
  decide +kernel
theorem row545 : checkRows check 545 1 := by
  unfold checkRows
  decide +kernel
theorem row546 : checkRows check 546 1 := by
  unfold checkRows
  decide +kernel
theorem row547 : checkRows check 547 1 := by
  unfold checkRows
  decide +kernel

theorem chunk136 : checkRows check 544 4 :=
  (@join check 544 2 2 (@join check 544 1 1 row544
  row545)
  (@join check 546 1 1 row546
  row547))

end StackBound.Strong
