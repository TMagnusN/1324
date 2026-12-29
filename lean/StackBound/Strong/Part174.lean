module

public import StackBound.Strong.Data
public import StackBound.Strong.Part170
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row696 : checkRows check 696 1 := by
  unfold checkRows
  decide +kernel
theorem row697 : checkRows check 697 1 := by
  unfold checkRows
  decide +kernel
theorem row698 : checkRows check 698 1 := by
  unfold checkRows
  decide +kernel
theorem row699 : checkRows check 699 1 := by
  unfold checkRows
  decide +kernel

theorem chunk174 : checkRows check 696 4 :=
  (@join check 696 2 2 (@join check 696 1 1 row696
  row697)
  (@join check 698 1 1 row698
  row699))

end StackBound.Strong
