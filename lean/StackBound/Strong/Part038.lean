module

public import StackBound.Strong.Data
public import StackBound.Strong.Part034
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row152 : checkRows check 152 1 := by
  unfold checkRows
  decide +kernel
theorem row153 : checkRows check 153 1 := by
  unfold checkRows
  decide +kernel
theorem row154 : checkRows check 154 1 := by
  unfold checkRows
  decide +kernel
theorem row155 : checkRows check 155 1 := by
  unfold checkRows
  decide +kernel

theorem chunk38 : checkRows check 152 4 :=
  (@join check 152 2 2 (@join check 152 1 1 row152
  row153)
  (@join check 154 1 1 row154
  row155))

end StackBound.Strong
