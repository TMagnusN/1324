module

public import StackBound.Strong.Data
public import StackBound.Strong.Part030
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row136 : checkRows check 136 1 := by
  unfold checkRows
  decide +kernel
theorem row137 : checkRows check 137 1 := by
  unfold checkRows
  decide +kernel
theorem row138 : checkRows check 138 1 := by
  unfold checkRows
  decide +kernel
theorem row139 : checkRows check 139 1 := by
  unfold checkRows
  decide +kernel

theorem chunk34 : checkRows check 136 4 :=
  (@join check 136 2 2 (@join check 136 1 1 row136
  row137)
  (@join check 138 1 1 row138
  row139))

end StackBound.Strong
