module

public import StackBound.Strong.Data
public import StackBound.Strong.Part052
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row224 : checkRows check 224 1 := by
  unfold checkRows
  decide +kernel
theorem row225 : checkRows check 225 1 := by
  unfold checkRows
  decide +kernel
theorem row226 : checkRows check 226 1 := by
  unfold checkRows
  decide +kernel
theorem row227 : checkRows check 227 1 := by
  unfold checkRows
  decide +kernel

theorem chunk56 : checkRows check 224 4 :=
  (@join check 224 2 2 (@join check 224 1 1 row224
  row225)
  (@join check 226 1 1 row226
  row227))

end StackBound.Strong
