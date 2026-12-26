module

public import StackBound.Strong.Data
public import StackBound.Strong.Part006
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row40 : checkRows check 40 1 := by
  unfold checkRows
  decide +kernel
theorem row41 : checkRows check 41 1 := by
  unfold checkRows
  decide +kernel
theorem row42 : checkRows check 42 1 := by
  unfold checkRows
  decide +kernel
theorem row43 : checkRows check 43 1 := by
  unfold checkRows
  decide +kernel

theorem chunk10 : checkRows check 40 4 :=
  (@join check 40 2 2 (@join check 40 1 1 row40
  row41)
  (@join check 42 1 1 row42
  row43))

end StackBound.Strong
