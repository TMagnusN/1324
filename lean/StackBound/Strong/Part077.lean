module

public import StackBound.Strong.Data
public import StackBound.Strong.Part073
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row308 : checkRows check 308 1 := by
  unfold checkRows
  decide +kernel
theorem row309 : checkRows check 309 1 := by
  unfold checkRows
  decide +kernel
theorem row310 : checkRows check 310 1 := by
  unfold checkRows
  decide +kernel
theorem row311 : checkRows check 311 1 := by
  unfold checkRows
  decide +kernel

theorem chunk77 : checkRows check 308 4 :=
  (@join check 308 2 2 (@join check 308 1 1 row308
  row309)
  (@join check 310 1 1 row310
  row311))

end StackBound.Strong
