module

public import StackBound.Strong.Data
public import StackBound.Strong.Part178
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row728 : checkRows check 728 1 := by
  unfold checkRows
  decide +kernel
theorem row729 : checkRows check 729 1 := by
  unfold checkRows
  decide +kernel
theorem row730 : checkRows check 730 1 := by
  unfold checkRows
  decide +kernel
theorem row731 : checkRows check 731 1 := by
  unfold checkRows
  decide +kernel

theorem chunk182 : checkRows check 728 4 :=
  (@join check 728 2 2 (@join check 728 1 1 row728
  row729)
  (@join check 730 1 1 row730
  row731))

end StackBound.Strong
