module

public import StackBound.Strong.Data
public import StackBound.Strong.Part162
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row664 : checkRows check 664 1 := by
  unfold checkRows
  decide +kernel
theorem row665 : checkRows check 665 1 := by
  unfold checkRows
  decide +kernel
theorem row666 : checkRows check 666 1 := by
  unfold checkRows
  decide +kernel
theorem row667 : checkRows check 667 1 := by
  unfold checkRows
  decide +kernel

theorem chunk166 : checkRows check 664 4 :=
  (@join check 664 2 2 (@join check 664 1 1 row664
  row665)
  (@join check 666 1 1 row666
  row667))

end StackBound.Strong
