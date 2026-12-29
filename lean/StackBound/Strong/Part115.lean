module

public import StackBound.Strong.Data
public import StackBound.Strong.Part111
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row460 : checkRows check 460 1 := by
  unfold checkRows
  decide +kernel
theorem row461 : checkRows check 461 1 := by
  unfold checkRows
  decide +kernel
theorem row462 : checkRows check 462 1 := by
  unfold checkRows
  decide +kernel
theorem row463 : checkRows check 463 1 := by
  unfold checkRows
  decide +kernel

theorem chunk115 : checkRows check 460 4 :=
  (@join check 460 2 2 (@join check 460 1 1 row460
  row461)
  (@join check 462 1 1 row462
  row463))

end StackBound.Strong
