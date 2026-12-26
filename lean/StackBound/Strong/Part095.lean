module

public import StackBound.Strong.Data
public import StackBound.Strong.Part091
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row380 : checkRows check 380 1 := by
  unfold checkRows
  decide +kernel
theorem row381 : checkRows check 381 1 := by
  unfold checkRows
  decide +kernel
theorem row382 : checkRows check 382 1 := by
  unfold checkRows
  decide +kernel
theorem row383 : checkRows check 383 1 := by
  unfold checkRows
  decide +kernel

theorem chunk95 : checkRows check 380 4 :=
  (@join check 380 2 2 (@join check 380 1 1 row380
  row381)
  (@join check 382 1 1 row382
  row383))

end StackBound.Strong
