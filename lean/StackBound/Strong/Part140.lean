module

public import StackBound.Strong.Data
public import StackBound.Strong.Part136
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row560 : checkRows check 560 1 := by
  unfold checkRows
  decide +kernel
theorem row561 : checkRows check 561 1 := by
  unfold checkRows
  decide +kernel
theorem row562 : checkRows check 562 1 := by
  unfold checkRows
  decide +kernel
theorem row563 : checkRows check 563 1 := by
  unfold checkRows
  decide +kernel

theorem chunk140 : checkRows check 560 4 :=
  (@join check 560 2 2 (@join check 560 1 1 row560
  row561)
  (@join check 562 1 1 row562
  row563))

end StackBound.Strong
