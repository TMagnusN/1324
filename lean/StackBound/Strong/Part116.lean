module

public import StackBound.Strong.Data
public import StackBound.Strong.Part112
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row464 : checkRows check 464 1 := by
  unfold checkRows
  decide +kernel
theorem row465 : checkRows check 465 1 := by
  unfold checkRows
  decide +kernel
theorem row466 : checkRows check 466 1 := by
  unfold checkRows
  decide +kernel
theorem row467 : checkRows check 467 1 := by
  unfold checkRows
  decide +kernel

theorem chunk116 : checkRows check 464 4 :=
  (@join check 464 2 2 (@join check 464 1 1 row464
  row465)
  (@join check 466 1 1 row466
  row467))

end StackBound.Strong
