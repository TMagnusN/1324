module

public import StackBound.Strong.Data

@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row0 : checkRows check 0 1 := by
  unfold checkRows
  decide +kernel
theorem row1 : checkRows check 1 1 := by
  unfold checkRows
  decide +kernel
theorem row2 : checkRows check 2 1 := by
  unfold checkRows
  decide +kernel
theorem row3 : checkRows check 3 1 := by
  unfold checkRows
  decide +kernel

theorem chunk0 : checkRows check 0 4 :=
  (@join check 0 2 2 (@join check 0 1 1 row0
  row1)
  (@join check 2 1 1 row2
  row3))

end StackBound.Strong
