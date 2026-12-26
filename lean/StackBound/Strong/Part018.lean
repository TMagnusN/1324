module

public import StackBound.Strong.Data
public import StackBound.Strong.Part014
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row72 : checkRows check 72 1 := by
  unfold checkRows
  decide +kernel
theorem row73 : checkRows check 73 1 := by
  unfold checkRows
  decide +kernel
theorem row74 : checkRows check 74 1 := by
  unfold checkRows
  decide +kernel
theorem row75 : checkRows check 75 1 := by
  unfold checkRows
  decide +kernel

theorem chunk18 : checkRows check 72 4 :=
  (@join check 72 2 2 (@join check 72 1 1 row72
  row73)
  (@join check 74 1 1 row74
  row75))

end StackBound.Strong
