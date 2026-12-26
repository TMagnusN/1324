module

public import StackBound.Strong.Data

@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row4 : checkRows check 4 1 := by
  unfold checkRows
  decide +kernel
theorem row5 : checkRows check 5 1 := by
  unfold checkRows
  decide +kernel
theorem row6 : checkRows check 6 1 := by
  unfold checkRows
  decide +kernel
theorem row7 : checkRows check 7 1 := by
  unfold checkRows
  decide +kernel

theorem chunk1 : checkRows check 4 4 :=
  (@join check 4 2 2 (@join check 4 1 1 row4
  row5)
  (@join check 6 1 1 row6
  row7))

end StackBound.Strong
