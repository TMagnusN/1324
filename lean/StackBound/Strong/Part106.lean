module

public import StackBound.Strong.Data
public import StackBound.Strong.Part102
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row424 : checkRows check 424 1 := by
  unfold checkRows
  decide +kernel
theorem row425 : checkRows check 425 1 := by
  unfold checkRows
  decide +kernel
theorem row426 : checkRows check 426 1 := by
  unfold checkRows
  decide +kernel
theorem row427 : checkRows check 427 1 := by
  unfold checkRows
  decide +kernel

theorem chunk106 : checkRows check 424 4 :=
  (@join check 424 2 2 (@join check 424 1 1 row424
  row425)
  (@join check 426 1 1 row426
  row427))

end StackBound.Strong
