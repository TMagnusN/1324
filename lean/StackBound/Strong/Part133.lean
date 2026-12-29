module

public import StackBound.Strong.Data
public import StackBound.Strong.Part129
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row532 : checkRows check 532 1 := by
  unfold checkRows
  decide +kernel
theorem row533 : checkRows check 533 1 := by
  unfold checkRows
  decide +kernel
theorem row534 : checkRows check 534 1 := by
  unfold checkRows
  decide +kernel
theorem row535 : checkRows check 535 1 := by
  unfold checkRows
  decide +kernel

theorem chunk133 : checkRows check 532 4 :=
  (@join check 532 2 2 (@join check 532 1 1 row532
  row533)
  (@join check 534 1 1 row534
  row535))

end StackBound.Strong
