module

public import StackBound.Strong.Data
public import StackBound.Strong.Part024
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row112 : checkRows check 112 1 := by
  unfold checkRows
  decide +kernel
theorem row113 : checkRows check 113 1 := by
  unfold checkRows
  decide +kernel
theorem row114 : checkRows check 114 1 := by
  unfold checkRows
  decide +kernel
theorem row115 : checkRows check 115 1 := by
  unfold checkRows
  decide +kernel

theorem chunk28 : checkRows check 112 4 :=
  (@join check 112 2 2 (@join check 112 1 1 row112
  row113)
  (@join check 114 1 1 row114
  row115))

end StackBound.Strong
