module

public import StackBound.Strong.Data
public import StackBound.Strong.Part169
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row692 : checkRows check 692 1 := by
  unfold checkRows
  decide +kernel
theorem row693 : checkRows check 693 1 := by
  unfold checkRows
  decide +kernel
theorem row694 : checkRows check 694 1 := by
  unfold checkRows
  decide +kernel
theorem row695 : checkRows check 695 1 := by
  unfold checkRows
  decide +kernel

theorem chunk173 : checkRows check 692 4 :=
  (@join check 692 2 2 (@join check 692 1 1 row692
  row693)
  (@join check 694 1 1 row694
  row695))

end StackBound.Strong
