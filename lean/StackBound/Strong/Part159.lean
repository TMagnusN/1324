module

public import StackBound.Strong.Data
public import StackBound.Strong.Part155
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row636 : checkRows check 636 1 := by
  unfold checkRows
  decide +kernel
theorem row637 : checkRows check 637 1 := by
  unfold checkRows
  decide +kernel
theorem row638 : checkRows check 638 1 := by
  unfold checkRows
  decide +kernel
theorem row639 : checkRows check 639 1 := by
  unfold checkRows
  decide +kernel

theorem chunk159 : checkRows check 636 4 :=
  (@join check 636 2 2 (@join check 636 1 1 row636
  row637)
  (@join check 638 1 1 row638
  row639))

end StackBound.Strong
