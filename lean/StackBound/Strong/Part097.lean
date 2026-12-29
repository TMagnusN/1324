module

public import StackBound.Strong.Data
public import StackBound.Strong.Part093
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row388 : checkRows check 388 1 := by
  unfold checkRows
  decide +kernel
theorem row389 : checkRows check 389 1 := by
  unfold checkRows
  decide +kernel
theorem row390 : checkRows check 390 1 := by
  unfold checkRows
  decide +kernel
theorem row391 : checkRows check 391 1 := by
  unfold checkRows
  decide +kernel

theorem chunk97 : checkRows check 388 4 :=
  (@join check 388 2 2 (@join check 388 1 1 row388
  row389)
  (@join check 390 1 1 row390
  row391))

end StackBound.Strong
