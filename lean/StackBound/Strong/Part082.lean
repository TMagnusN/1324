module

public import StackBound.Strong.Data
public import StackBound.Strong.Part078
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row328 : checkRows check 328 1 := by
  unfold checkRows
  decide +kernel
theorem row329 : checkRows check 329 1 := by
  unfold checkRows
  decide +kernel
theorem row330 : checkRows check 330 1 := by
  unfold checkRows
  decide +kernel
theorem row331 : checkRows check 331 1 := by
  unfold checkRows
  decide +kernel

theorem chunk82 : checkRows check 328 4 :=
  (@join check 328 2 2 (@join check 328 1 1 row328
  row329)
  (@join check 330 1 1 row330
  row331))

end StackBound.Strong
