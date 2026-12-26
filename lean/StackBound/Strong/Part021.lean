module

public import StackBound.Strong.Data
public import StackBound.Strong.Part017
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row84 : checkRows check 84 1 := by
  unfold checkRows
  decide +kernel
theorem row85 : checkRows check 85 1 := by
  unfold checkRows
  decide +kernel
theorem row86 : checkRows check 86 1 := by
  unfold checkRows
  decide +kernel
theorem row87 : checkRows check 87 1 := by
  unfold checkRows
  decide +kernel

theorem chunk21 : checkRows check 84 4 :=
  (@join check 84 2 2 (@join check 84 1 1 row84
  row85)
  (@join check 86 1 1 row86
  row87))

end StackBound.Strong
