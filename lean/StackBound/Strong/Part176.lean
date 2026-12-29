module

public import StackBound.Strong.Data
public import StackBound.Strong.Part172
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row704 : checkRows check 704 1 := by
  unfold checkRows
  decide +kernel
theorem row705 : checkRows check 705 1 := by
  unfold checkRows
  decide +kernel
theorem row706 : checkRows check 706 1 := by
  unfold checkRows
  decide +kernel
theorem row707 : checkRows check 707 1 := by
  unfold checkRows
  decide +kernel

theorem chunk176 : checkRows check 704 4 :=
  (@join check 704 2 2 (@join check 704 1 1 row704
  row705)
  (@join check 706 1 1 row706
  row707))

end StackBound.Strong
