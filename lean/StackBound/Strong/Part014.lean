module

public import StackBound.Strong.Data
public import StackBound.Strong.Part010
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row56 : checkRows check 56 1 := by
  unfold checkRows
  decide +kernel
theorem row57 : checkRows check 57 1 := by
  unfold checkRows
  decide +kernel
theorem row58 : checkRows check 58 1 := by
  unfold checkRows
  decide +kernel
theorem row59 : checkRows check 59 1 := by
  unfold checkRows
  decide +kernel

theorem chunk14 : checkRows check 56 4 :=
  (@join check 56 2 2 (@join check 56 1 1 row56
  row57)
  (@join check 58 1 1 row58
  row59))

end StackBound.Strong
