module

public import StackBound.Strong.Data

@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row12 : checkRows check 12 1 := by
  unfold checkRows
  decide +kernel
theorem row13 : checkRows check 13 1 := by
  unfold checkRows
  decide +kernel
theorem row14 : checkRows check 14 1 := by
  unfold checkRows
  decide +kernel
theorem row15 : checkRows check 15 1 := by
  unfold checkRows
  decide +kernel

theorem chunk3 : checkRows check 12 4 :=
  (@join check 12 2 2 (@join check 12 1 1 row12
  row13)
  (@join check 14 1 1 row14
  row15))

end StackBound.Strong
