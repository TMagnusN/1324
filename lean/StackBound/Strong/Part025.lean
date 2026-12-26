module

public import StackBound.Strong.Data
public import StackBound.Strong.Part021
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row100 : checkRows check 100 1 := by
  unfold checkRows
  decide +kernel
theorem row101 : checkRows check 101 1 := by
  unfold checkRows
  decide +kernel
theorem row102 : checkRows check 102 1 := by
  unfold checkRows
  decide +kernel
theorem row103 : checkRows check 103 1 := by
  unfold checkRows
  decide +kernel

theorem chunk25 : checkRows check 100 4 :=
  (@join check 100 2 2 (@join check 100 1 1 row100
  row101)
  (@join check 102 1 1 row102
  row103))

end StackBound.Strong
