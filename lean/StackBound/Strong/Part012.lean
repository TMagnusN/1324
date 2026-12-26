module

public import StackBound.Strong.Data
public import StackBound.Strong.Part008
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row48 : checkRows check 48 1 := by
  unfold checkRows
  decide +kernel
theorem row49 : checkRows check 49 1 := by
  unfold checkRows
  decide +kernel
theorem row50 : checkRows check 50 1 := by
  unfold checkRows
  decide +kernel
theorem row51 : checkRows check 51 1 := by
  unfold checkRows
  decide +kernel

theorem chunk12 : checkRows check 48 4 :=
  (@join check 48 2 2 (@join check 48 1 1 row48
  row49)
  (@join check 50 1 1 row50
  row51))

end StackBound.Strong
