module

public import StackBound.Strong.Data
public import StackBound.Strong.Part083
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row348 : checkRows check 348 1 := by
  unfold checkRows
  decide +kernel
theorem row349 : checkRows check 349 1 := by
  unfold checkRows
  decide +kernel
theorem row350 : checkRows check 350 1 := by
  unfold checkRows
  decide +kernel
theorem row351 : checkRows check 351 1 := by
  unfold checkRows
  decide +kernel

theorem chunk87 : checkRows check 348 4 :=
  (@join check 348 2 2 (@join check 348 1 1 row348
  row349)
  (@join check 350 1 1 row350
  row351))

end StackBound.Strong
