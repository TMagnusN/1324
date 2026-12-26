module

public import StackBound.Strong.Data
public import StackBound.Strong.Part042
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row184 : checkRows check 184 1 := by
  unfold checkRows
  decide +kernel
theorem row185 : checkRows check 185 1 := by
  unfold checkRows
  decide +kernel
theorem row186 : checkRows check 186 1 := by
  unfold checkRows
  decide +kernel
theorem row187 : checkRows check 187 1 := by
  unfold checkRows
  decide +kernel

theorem chunk46 : checkRows check 184 4 :=
  (@join check 184 2 2 (@join check 184 1 1 row184
  row185)
  (@join check 186 1 1 row186
  row187))

end StackBound.Strong
