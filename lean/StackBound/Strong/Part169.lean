module

public import StackBound.Strong.Data
public import StackBound.Strong.Part165
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row676 : checkRows check 676 1 := by
  unfold checkRows
  decide +kernel
theorem row677 : checkRows check 677 1 := by
  unfold checkRows
  decide +kernel
theorem row678 : checkRows check 678 1 := by
  unfold checkRows
  decide +kernel
theorem row679 : checkRows check 679 1 := by
  unfold checkRows
  decide +kernel

theorem chunk169 : checkRows check 676 4 :=
  (@join check 676 2 2 (@join check 676 1 1 row676
  row677)
  (@join check 678 1 1 row678
  row679))

end StackBound.Strong
