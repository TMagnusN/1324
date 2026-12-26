module

public import StackBound.Strong.Data
public import StackBound.Strong.Part026
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row120 : checkRows check 120 1 := by
  unfold checkRows
  decide +kernel
theorem row121 : checkRows check 121 1 := by
  unfold checkRows
  decide +kernel
theorem row122 : checkRows check 122 1 := by
  unfold checkRows
  decide +kernel
theorem row123 : checkRows check 123 1 := by
  unfold checkRows
  decide +kernel

theorem chunk30 : checkRows check 120 4 :=
  (@join check 120 2 2 (@join check 120 1 1 row120
  row121)
  (@join check 122 1 1 row122
  row123))

end StackBound.Strong
