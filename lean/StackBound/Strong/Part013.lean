module

public import StackBound.Strong.Data
public import StackBound.Strong.Part009
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row52 : checkRows check 52 1 := by
  unfold checkRows
  decide +kernel
theorem row53 : checkRows check 53 1 := by
  unfold checkRows
  decide +kernel
theorem row54 : checkRows check 54 1 := by
  unfold checkRows
  decide +kernel
theorem row55 : checkRows check 55 1 := by
  unfold checkRows
  decide +kernel

theorem chunk13 : checkRows check 52 4 :=
  (@join check 52 2 2 (@join check 52 1 1 row52
  row53)
  (@join check 54 1 1 row54
  row55))

end StackBound.Strong
