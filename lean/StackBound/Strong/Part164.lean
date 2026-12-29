module

public import StackBound.Strong.Data
public import StackBound.Strong.Part160
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row656 : checkRows check 656 1 := by
  unfold checkRows
  decide +kernel
theorem row657 : checkRows check 657 1 := by
  unfold checkRows
  decide +kernel
theorem row658 : checkRows check 658 1 := by
  unfold checkRows
  decide +kernel
theorem row659 : checkRows check 659 1 := by
  unfold checkRows
  decide +kernel

theorem chunk164 : checkRows check 656 4 :=
  (@join check 656 2 2 (@join check 656 1 1 row656
  row657)
  (@join check 658 1 1 row658
  row659))

end StackBound.Strong
