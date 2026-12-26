module

public import StackBound.Strong.Data
public import StackBound.Strong.Part001
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row20 : checkRows check 20 1 := by
  unfold checkRows
  decide +kernel
theorem row21 : checkRows check 21 1 := by
  unfold checkRows
  decide +kernel
theorem row22 : checkRows check 22 1 := by
  unfold checkRows
  decide +kernel
theorem row23 : checkRows check 23 1 := by
  unfold checkRows
  decide +kernel

theorem chunk5 : checkRows check 20 4 :=
  (@join check 20 2 2 (@join check 20 1 1 row20
  row21)
  (@join check 22 1 1 row22
  row23))

end StackBound.Strong
