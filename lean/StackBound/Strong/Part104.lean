module

public import StackBound.Strong.Data
public import StackBound.Strong.Part100
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row416 : checkRows check 416 1 := by
  unfold checkRows
  decide +kernel
theorem row417 : checkRows check 417 1 := by
  unfold checkRows
  decide +kernel
theorem row418 : checkRows check 418 1 := by
  unfold checkRows
  decide +kernel
theorem row419 : checkRows check 419 1 := by
  unfold checkRows
  decide +kernel

theorem chunk104 : checkRows check 416 4 :=
  (@join check 416 2 2 (@join check 416 1 1 row416
  row417)
  (@join check 418 1 1 row418
  row419))

end StackBound.Strong
