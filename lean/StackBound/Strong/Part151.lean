module

public import StackBound.Strong.Data
public import StackBound.Strong.Part147
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row604 : checkRows check 604 1 := by
  unfold checkRows
  decide +kernel
theorem row605 : checkRows check 605 1 := by
  unfold checkRows
  decide +kernel
theorem row606 : checkRows check 606 1 := by
  unfold checkRows
  decide +kernel
theorem row607 : checkRows check 607 1 := by
  unfold checkRows
  decide +kernel

theorem chunk151 : checkRows check 604 4 :=
  (@join check 604 2 2 (@join check 604 1 1 row604
  row605)
  (@join check 606 1 1 row606
  row607))

end StackBound.Strong
