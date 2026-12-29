module

public import StackBound.Strong.Data
public import StackBound.Strong.Part184
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row752 : checkRows check 752 1 := by
  unfold checkRows
  decide +kernel
theorem row753 : checkRows check 753 1 := by
  unfold checkRows
  decide +kernel
theorem row754 : checkRows check 754 1 := by
  unfold checkRows
  decide +kernel
theorem row755 : checkRows check 755 1 := by
  unfold checkRows
  decide +kernel

theorem chunk188 : checkRows check 752 4 :=
  (@join check 752 2 2 (@join check 752 1 1 row752
  row753)
  (@join check 754 1 1 row754
  row755))

end StackBound.Strong
