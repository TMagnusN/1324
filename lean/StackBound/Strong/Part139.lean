module

public import StackBound.Strong.Data
public import StackBound.Strong.Part135
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row556 : checkRows check 556 1 := by
  unfold checkRows
  decide +kernel
theorem row557 : checkRows check 557 1 := by
  unfold checkRows
  decide +kernel
theorem row558 : checkRows check 558 1 := by
  unfold checkRows
  decide +kernel
theorem row559 : checkRows check 559 1 := by
  unfold checkRows
  decide +kernel

theorem chunk139 : checkRows check 556 4 :=
  (@join check 556 2 2 (@join check 556 1 1 row556
  row557)
  (@join check 558 1 1 row558
  row559))

end StackBound.Strong
