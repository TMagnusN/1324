module

public import StackBound.Strong.Data
public import StackBound.Strong.Part037
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row164 : checkRows check 164 1 := by
  unfold checkRows
  decide +kernel
theorem row165 : checkRows check 165 1 := by
  unfold checkRows
  decide +kernel
theorem row166 : checkRows check 166 1 := by
  unfold checkRows
  decide +kernel
theorem row167 : checkRows check 167 1 := by
  unfold checkRows
  decide +kernel

theorem chunk41 : checkRows check 164 4 :=
  (@join check 164 2 2 (@join check 164 1 1 row164
  row165)
  (@join check 166 1 1 row166
  row167))

end StackBound.Strong
