module

public import StackBound.Strong.Data
public import StackBound.Strong.Part106
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row440 : checkRows check 440 1 := by
  unfold checkRows
  decide +kernel
theorem row441 : checkRows check 441 1 := by
  unfold checkRows
  decide +kernel
theorem row442 : checkRows check 442 1 := by
  unfold checkRows
  decide +kernel
theorem row443 : checkRows check 443 1 := by
  unfold checkRows
  decide +kernel

theorem chunk110 : checkRows check 440 4 :=
  (@join check 440 2 2 (@join check 440 1 1 row440
  row441)
  (@join check 442 1 1 row442
  row443))

end StackBound.Strong
