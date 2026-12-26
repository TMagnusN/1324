module

public import StackBound.Strong.Data
public import StackBound.Strong.Part029
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row132 : checkRows check 132 1 := by
  unfold checkRows
  decide +kernel
theorem row133 : checkRows check 133 1 := by
  unfold checkRows
  decide +kernel
theorem row134 : checkRows check 134 1 := by
  unfold checkRows
  decide +kernel
theorem row135 : checkRows check 135 1 := by
  unfold checkRows
  decide +kernel

theorem chunk33 : checkRows check 132 4 :=
  (@join check 132 2 2 (@join check 132 1 1 row132
  row133)
  (@join check 134 1 1 row134
  row135))

end StackBound.Strong
