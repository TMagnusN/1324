module

public import StackBound.Strong.Data
public import StackBound.Strong.Part142
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row584 : checkRows check 584 1 := by
  unfold checkRows
  decide +kernel
theorem row585 : checkRows check 585 1 := by
  unfold checkRows
  decide +kernel
theorem row586 : checkRows check 586 1 := by
  unfold checkRows
  decide +kernel
theorem row587 : checkRows check 587 1 := by
  unfold checkRows
  decide +kernel

theorem chunk146 : checkRows check 584 4 :=
  (@join check 584 2 2 (@join check 584 1 1 row584
  row585)
  (@join check 586 1 1 row586
  row587))

end StackBound.Strong
