module

public import StackBound.Strong.Data
public import StackBound.Strong.Part027
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row124 : checkRows check 124 1 := by
  unfold checkRows
  decide +kernel
theorem row125 : checkRows check 125 1 := by
  unfold checkRows
  decide +kernel
theorem row126 : checkRows check 126 1 := by
  unfold checkRows
  decide +kernel
theorem row127 : checkRows check 127 1 := by
  unfold checkRows
  decide +kernel

theorem chunk31 : checkRows check 124 4 :=
  (@join check 124 2 2 (@join check 124 1 1 row124
  row125)
  (@join check 126 1 1 row126
  row127))

end StackBound.Strong
