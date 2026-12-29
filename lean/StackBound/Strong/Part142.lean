module

public import StackBound.Strong.Data
public import StackBound.Strong.Part138
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row568 : checkRows check 568 1 := by
  unfold checkRows
  decide +kernel
theorem row569 : checkRows check 569 1 := by
  unfold checkRows
  decide +kernel
theorem row570 : checkRows check 570 1 := by
  unfold checkRows
  decide +kernel
theorem row571 : checkRows check 571 1 := by
  unfold checkRows
  decide +kernel

theorem chunk142 : checkRows check 568 4 :=
  (@join check 568 2 2 (@join check 568 1 1 row568
  row569)
  (@join check 570 1 1 row570
  row571))

end StackBound.Strong
