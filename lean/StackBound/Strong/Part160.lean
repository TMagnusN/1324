module

public import StackBound.Strong.Data
public import StackBound.Strong.Part156
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row640 : checkRows check 640 1 := by
  unfold checkRows
  decide +kernel
theorem row641 : checkRows check 641 1 := by
  unfold checkRows
  decide +kernel
theorem row642 : checkRows check 642 1 := by
  unfold checkRows
  decide +kernel
theorem row643 : checkRows check 643 1 := by
  unfold checkRows
  decide +kernel

theorem chunk160 : checkRows check 640 4 :=
  (@join check 640 2 2 (@join check 640 1 1 row640
  row641)
  (@join check 642 1 1 row642
  row643))

end StackBound.Strong
