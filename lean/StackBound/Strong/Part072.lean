module

public import StackBound.Strong.Data
public import StackBound.Strong.Part068
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row288 : checkRows check 288 1 := by
  unfold checkRows
  decide +kernel
theorem row289 : checkRows check 289 1 := by
  unfold checkRows
  decide +kernel
theorem row290 : checkRows check 290 1 := by
  unfold checkRows
  decide +kernel
theorem row291 : checkRows check 291 1 := by
  unfold checkRows
  decide +kernel

theorem chunk72 : checkRows check 288 4 :=
  (@join check 288 2 2 (@join check 288 1 1 row288
  row289)
  (@join check 290 1 1 row290
  row291))

end StackBound.Strong
