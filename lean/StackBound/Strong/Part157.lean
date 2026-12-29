module

public import StackBound.Strong.Data
public import StackBound.Strong.Part153
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row628 : checkRows check 628 1 := by
  unfold checkRows
  decide +kernel
theorem row629 : checkRows check 629 1 := by
  unfold checkRows
  decide +kernel
theorem row630 : checkRows check 630 1 := by
  unfold checkRows
  decide +kernel
theorem row631 : checkRows check 631 1 := by
  unfold checkRows
  decide +kernel

theorem chunk157 : checkRows check 628 4 :=
  (@join check 628 2 2 (@join check 628 1 1 row628
  row629)
  (@join check 630 1 1 row630
  row631))

end StackBound.Strong
