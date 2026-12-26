module

public import StackBound.Strong.Data
public import StackBound.Strong.Part028
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row128 : checkRows check 128 1 := by
  unfold checkRows
  decide +kernel
theorem row129 : checkRows check 129 1 := by
  unfold checkRows
  decide +kernel
theorem row130 : checkRows check 130 1 := by
  unfold checkRows
  decide +kernel
theorem row131 : checkRows check 131 1 := by
  unfold checkRows
  decide +kernel

theorem chunk32 : checkRows check 128 4 :=
  (@join check 128 2 2 (@join check 128 1 1 row128
  row129)
  (@join check 130 1 1 row130
  row131))

end StackBound.Strong
