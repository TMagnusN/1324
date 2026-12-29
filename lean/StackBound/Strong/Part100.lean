module

public import StackBound.Strong.Data
public import StackBound.Strong.Part096
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row400 : checkRows check 400 1 := by
  unfold checkRows
  decide +kernel
theorem row401 : checkRows check 401 1 := by
  unfold checkRows
  decide +kernel
theorem row402 : checkRows check 402 1 := by
  unfold checkRows
  decide +kernel
theorem row403 : checkRows check 403 1 := by
  unfold checkRows
  decide +kernel

theorem chunk100 : checkRows check 400 4 :=
  (@join check 400 2 2 (@join check 400 1 1 row400
  row401)
  (@join check 402 1 1 row402
  row403))

end StackBound.Strong
