module

public import StackBound.Strong.Data
public import StackBound.Strong.Part019
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row92 : checkRows check 92 1 := by
  unfold checkRows
  decide +kernel
theorem row93 : checkRows check 93 1 := by
  unfold checkRows
  decide +kernel
theorem row94 : checkRows check 94 1 := by
  unfold checkRows
  decide +kernel
theorem row95 : checkRows check 95 1 := by
  unfold checkRows
  decide +kernel

theorem chunk23 : checkRows check 92 4 :=
  (@join check 92 2 2 (@join check 92 1 1 row92
  row93)
  (@join check 94 1 1 row94
  row95))

end StackBound.Strong
