module

public import StackBound.Strong.Data
public import StackBound.Strong.Part041
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row180 : checkRows check 180 1 := by
  unfold checkRows
  decide +kernel
theorem row181 : checkRows check 181 1 := by
  unfold checkRows
  decide +kernel
theorem row182 : checkRows check 182 1 := by
  unfold checkRows
  decide +kernel
theorem row183 : checkRows check 183 1 := by
  unfold checkRows
  decide +kernel

theorem chunk45 : checkRows check 180 4 :=
  (@join check 180 2 2 (@join check 180 1 1 row180
  row181)
  (@join check 182 1 1 row182
  row183))

end StackBound.Strong
