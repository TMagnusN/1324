module

public import StackBound.Strong.Data
public import StackBound.Strong.Part080
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row336 : checkRows check 336 1 := by
  unfold checkRows
  decide +kernel
theorem row337 : checkRows check 337 1 := by
  unfold checkRows
  decide +kernel
theorem row338 : checkRows check 338 1 := by
  unfold checkRows
  decide +kernel
theorem row339 : checkRows check 339 1 := by
  unfold checkRows
  decide +kernel

theorem chunk84 : checkRows check 336 4 :=
  (@join check 336 2 2 (@join check 336 1 1 row336
  row337)
  (@join check 338 1 1 row338
  row339))

end StackBound.Strong
