module

public import StackBound.Strong.Data
public import StackBound.Strong.Part152
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row624 : checkRows check 624 1 := by
  unfold checkRows
  decide +kernel
theorem row625 : checkRows check 625 1 := by
  unfold checkRows
  decide +kernel
theorem row626 : checkRows check 626 1 := by
  unfold checkRows
  decide +kernel
theorem row627 : checkRows check 627 1 := by
  unfold checkRows
  decide +kernel

theorem chunk156 : checkRows check 624 4 :=
  (@join check 624 2 2 (@join check 624 1 1 row624
  row625)
  (@join check 626 1 1 row626
  row627))

end StackBound.Strong
