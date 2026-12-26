module

public import StackBound.Strong.Data
public import StackBound.Strong.Part018
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row88 : checkRows check 88 1 := by
  unfold checkRows
  decide +kernel
theorem row89 : checkRows check 89 1 := by
  unfold checkRows
  decide +kernel
theorem row90 : checkRows check 90 1 := by
  unfold checkRows
  decide +kernel
theorem row91 : checkRows check 91 1 := by
  unfold checkRows
  decide +kernel

theorem chunk22 : checkRows check 88 4 :=
  (@join check 88 2 2 (@join check 88 1 1 row88
  row89)
  (@join check 90 1 1 row90
  row91))

end StackBound.Strong
