module

public import StackBound.Strong.Data
public import StackBound.Strong.Part154
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row632 : checkRows check 632 1 := by
  unfold checkRows
  decide +kernel
theorem row633 : checkRows check 633 1 := by
  unfold checkRows
  decide +kernel
theorem row634 : checkRows check 634 1 := by
  unfold checkRows
  decide +kernel
theorem row635 : checkRows check 635 1 := by
  unfold checkRows
  decide +kernel

theorem chunk158 : checkRows check 632 4 :=
  (@join check 632 2 2 (@join check 632 1 1 row632
  row633)
  (@join check 634 1 1 row634
  row635))

end StackBound.Strong
