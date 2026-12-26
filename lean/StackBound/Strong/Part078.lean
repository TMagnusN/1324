module

public import StackBound.Strong.Data
public import StackBound.Strong.Part074
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row312 : checkRows check 312 1 := by
  unfold checkRows
  decide +kernel
theorem row313 : checkRows check 313 1 := by
  unfold checkRows
  decide +kernel
theorem row314 : checkRows check 314 1 := by
  unfold checkRows
  decide +kernel
theorem row315 : checkRows check 315 1 := by
  unfold checkRows
  decide +kernel

theorem chunk78 : checkRows check 312 4 :=
  (@join check 312 2 2 (@join check 312 1 1 row312
  row313)
  (@join check 314 1 1 row314
  row315))

end StackBound.Strong
