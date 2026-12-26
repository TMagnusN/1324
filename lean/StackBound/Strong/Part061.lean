module

public import StackBound.Strong.Data
public import StackBound.Strong.Part057
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row244 : checkRows check 244 1 := by
  unfold checkRows
  decide +kernel
theorem row245 : checkRows check 245 1 := by
  unfold checkRows
  decide +kernel
theorem row246 : checkRows check 246 1 := by
  unfold checkRows
  decide +kernel
theorem row247 : checkRows check 247 1 := by
  unfold checkRows
  decide +kernel

theorem chunk61 : checkRows check 244 4 :=
  (@join check 244 2 2 (@join check 244 1 1 row244
  row245)
  (@join check 246 1 1 row246
  row247))

end StackBound.Strong
