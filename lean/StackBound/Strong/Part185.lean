module

public import StackBound.Strong.Data
public import StackBound.Strong.Part181
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row740 : checkRows check 740 1 := by
  unfold checkRows
  decide +kernel
theorem row741 : checkRows check 741 1 := by
  unfold checkRows
  decide +kernel
theorem row742 : checkRows check 742 1 := by
  unfold checkRows
  decide +kernel
theorem row743 : checkRows check 743 1 := by
  unfold checkRows
  decide +kernel

theorem chunk185 : checkRows check 740 4 :=
  (@join check 740 2 2 (@join check 740 1 1 row740
  row741)
  (@join check 742 1 1 row742
  row743))

end StackBound.Strong
