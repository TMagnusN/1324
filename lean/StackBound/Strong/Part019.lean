module

public import StackBound.Strong.Data
public import StackBound.Strong.Part015
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row76 : checkRows check 76 1 := by
  unfold checkRows
  decide +kernel
theorem row77 : checkRows check 77 1 := by
  unfold checkRows
  decide +kernel
theorem row78 : checkRows check 78 1 := by
  unfold checkRows
  decide +kernel
theorem row79 : checkRows check 79 1 := by
  unfold checkRows
  decide +kernel

theorem chunk19 : checkRows check 76 4 :=
  (@join check 76 2 2 (@join check 76 1 1 row76
  row77)
  (@join check 78 1 1 row78
  row79))

end StackBound.Strong
