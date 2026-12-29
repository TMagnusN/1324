module

public import StackBound.Strong.Data
public import StackBound.Strong.Part101
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row420 : checkRows check 420 1 := by
  unfold checkRows
  decide +kernel
theorem row421 : checkRows check 421 1 := by
  unfold checkRows
  decide +kernel
theorem row422 : checkRows check 422 1 := by
  unfold checkRows
  decide +kernel
theorem row423 : checkRows check 423 1 := by
  unfold checkRows
  decide +kernel

theorem chunk105 : checkRows check 420 4 :=
  (@join check 420 2 2 (@join check 420 1 1 row420
  row421)
  (@join check 422 1 1 row422
  row423))

end StackBound.Strong
