module

public import StackBound.Strong.Data
public import StackBound.Strong.Part103
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row428 : checkRows check 428 1 := by
  unfold checkRows
  decide +kernel
theorem row429 : checkRows check 429 1 := by
  unfold checkRows
  decide +kernel
theorem row430 : checkRows check 430 1 := by
  unfold checkRows
  decide +kernel
theorem row431 : checkRows check 431 1 := by
  unfold checkRows
  decide +kernel

theorem chunk107 : checkRows check 428 4 :=
  (@join check 428 2 2 (@join check 428 1 1 row428
  row429)
  (@join check 430 1 1 row430
  row431))

end StackBound.Strong
