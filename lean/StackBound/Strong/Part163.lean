module

public import StackBound.Strong.Data
public import StackBound.Strong.Part159
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row652 : checkRows check 652 1 := by
  unfold checkRows
  decide +kernel
theorem row653 : checkRows check 653 1 := by
  unfold checkRows
  decide +kernel
theorem row654 : checkRows check 654 1 := by
  unfold checkRows
  decide +kernel
theorem row655 : checkRows check 655 1 := by
  unfold checkRows
  decide +kernel

theorem chunk163 : checkRows check 652 4 :=
  (@join check 652 2 2 (@join check 652 1 1 row652
  row653)
  (@join check 654 1 1 row654
  row655))

end StackBound.Strong
