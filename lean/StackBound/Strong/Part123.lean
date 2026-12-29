module

public import StackBound.Strong.Data
public import StackBound.Strong.Part119
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row492 : checkRows check 492 1 := by
  unfold checkRows
  decide +kernel
theorem row493 : checkRows check 493 1 := by
  unfold checkRows
  decide +kernel
theorem row494 : checkRows check 494 1 := by
  unfold checkRows
  decide +kernel
theorem row495 : checkRows check 495 1 := by
  unfold checkRows
  decide +kernel

theorem chunk123 : checkRows check 492 4 :=
  (@join check 492 2 2 (@join check 492 1 1 row492
  row493)
  (@join check 494 1 1 row494
  row495))

end StackBound.Strong
