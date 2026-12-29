module

public import StackBound.Strong.Data
public import StackBound.Strong.Part144
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row592 : checkRows check 592 1 := by
  unfold checkRows
  decide +kernel
theorem row593 : checkRows check 593 1 := by
  unfold checkRows
  decide +kernel
theorem row594 : checkRows check 594 1 := by
  unfold checkRows
  decide +kernel
theorem row595 : checkRows check 595 1 := by
  unfold checkRows
  decide +kernel

theorem chunk148 : checkRows check 592 4 :=
  (@join check 592 2 2 (@join check 592 1 1 row592
  row593)
  (@join check 594 1 1 row594
  row595))

end StackBound.Strong
