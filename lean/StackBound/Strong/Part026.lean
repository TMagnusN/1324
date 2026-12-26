module

public import StackBound.Strong.Data
public import StackBound.Strong.Part022
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row104 : checkRows check 104 1 := by
  unfold checkRows
  decide +kernel
theorem row105 : checkRows check 105 1 := by
  unfold checkRows
  decide +kernel
theorem row106 : checkRows check 106 1 := by
  unfold checkRows
  decide +kernel
theorem row107 : checkRows check 107 1 := by
  unfold checkRows
  decide +kernel

theorem chunk26 : checkRows check 104 4 :=
  (@join check 104 2 2 (@join check 104 1 1 row104
  row105)
  (@join check 106 1 1 row106
  row107))

end StackBound.Strong
