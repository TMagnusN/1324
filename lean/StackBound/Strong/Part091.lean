module

public import StackBound.Strong.Data
public import StackBound.Strong.Part087
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row364 : checkRows check 364 1 := by
  unfold checkRows
  decide +kernel
theorem row365 : checkRows check 365 1 := by
  unfold checkRows
  decide +kernel
theorem row366 : checkRows check 366 1 := by
  unfold checkRows
  decide +kernel
theorem row367 : checkRows check 367 1 := by
  unfold checkRows
  decide +kernel

theorem chunk91 : checkRows check 364 4 :=
  (@join check 364 2 2 (@join check 364 1 1 row364
  row365)
  (@join check 366 1 1 row366
  row367))

end StackBound.Strong
