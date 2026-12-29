module

public import StackBound.Strong.Data
public import StackBound.Strong.Part117
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row484 : checkRows check 484 1 := by
  unfold checkRows
  decide +kernel
theorem row485 : checkRows check 485 1 := by
  unfold checkRows
  decide +kernel
theorem row486 : checkRows check 486 1 := by
  unfold checkRows
  decide +kernel
theorem row487 : checkRows check 487 1 := by
  unfold checkRows
  decide +kernel

theorem chunk121 : checkRows check 484 4 :=
  (@join check 484 2 2 (@join check 484 1 1 row484
  row485)
  (@join check 486 1 1 row486
  row487))

end StackBound.Strong
