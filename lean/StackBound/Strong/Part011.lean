module

public import StackBound.Strong.Data
public import StackBound.Strong.Part007
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row44 : checkRows check 44 1 := by
  unfold checkRows
  decide +kernel
theorem row45 : checkRows check 45 1 := by
  unfold checkRows
  decide +kernel
theorem row46 : checkRows check 46 1 := by
  unfold checkRows
  decide +kernel
theorem row47 : checkRows check 47 1 := by
  unfold checkRows
  decide +kernel

theorem chunk11 : checkRows check 44 4 :=
  (@join check 44 2 2 (@join check 44 1 1 row44
  row45)
  (@join check 46 1 1 row46
  row47))

end StackBound.Strong
