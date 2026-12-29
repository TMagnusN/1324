module

public import StackBound.Strong.Data
public import StackBound.Strong.Part174
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row712 : checkRows check 712 1 := by
  unfold checkRows
  decide +kernel
theorem row713 : checkRows check 713 1 := by
  unfold checkRows
  decide +kernel
theorem row714 : checkRows check 714 1 := by
  unfold checkRows
  decide +kernel
theorem row715 : checkRows check 715 1 := by
  unfold checkRows
  decide +kernel

theorem chunk178 : checkRows check 712 4 :=
  (@join check 712 2 2 (@join check 712 1 1 row712
  row713)
  (@join check 714 1 1 row714
  row715))

end StackBound.Strong
