module

public import StackBound.Strong.Data
public import StackBound.Strong.Part148
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row608 : checkRows check 608 1 := by
  unfold checkRows
  decide +kernel
theorem row609 : checkRows check 609 1 := by
  unfold checkRows
  decide +kernel
theorem row610 : checkRows check 610 1 := by
  unfold checkRows
  decide +kernel
theorem row611 : checkRows check 611 1 := by
  unfold checkRows
  decide +kernel

theorem chunk152 : checkRows check 608 4 :=
  (@join check 608 2 2 (@join check 608 1 1 row608
  row609)
  (@join check 610 1 1 row610
  row611))

end StackBound.Strong
