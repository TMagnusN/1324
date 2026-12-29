module

public import StackBound.Strong.Data
public import StackBound.Strong.Part146
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row600 : checkRows check 600 1 := by
  unfold checkRows
  decide +kernel
theorem row601 : checkRows check 601 1 := by
  unfold checkRows
  decide +kernel
theorem row602 : checkRows check 602 1 := by
  unfold checkRows
  decide +kernel
theorem row603 : checkRows check 603 1 := by
  unfold checkRows
  decide +kernel

theorem chunk150 : checkRows check 600 4 :=
  (@join check 600 2 2 (@join check 600 1 1 row600
  row601)
  (@join check 602 1 1 row602
  row603))

end StackBound.Strong
