module

public import StackBound.Strong.Data

@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row8 : checkRows check 8 1 := by
  unfold checkRows
  decide +kernel
theorem row9 : checkRows check 9 1 := by
  unfold checkRows
  decide +kernel
theorem row10 : checkRows check 10 1 := by
  unfold checkRows
  decide +kernel
theorem row11 : checkRows check 11 1 := by
  unfold checkRows
  decide +kernel

theorem chunk2 : checkRows check 8 4 :=
  (@join check 8 2 2 (@join check 8 1 1 row8
  row9)
  (@join check 10 1 1 row10
  row11))

end StackBound.Strong
