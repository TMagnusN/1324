module

public import StackBound.Strong.Data
public import StackBound.Strong.Part105
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row436 : checkRows check 436 1 := by
  unfold checkRows
  decide +kernel
theorem row437 : checkRows check 437 1 := by
  unfold checkRows
  decide +kernel
theorem row438 : checkRows check 438 1 := by
  unfold checkRows
  decide +kernel
theorem row439 : checkRows check 439 1 := by
  unfold checkRows
  decide +kernel

theorem chunk109 : checkRows check 436 4 :=
  (@join check 436 2 2 (@join check 436 1 1 row436
  row437)
  (@join check 438 1 1 row438
  row439))

end StackBound.Strong
