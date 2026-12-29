module

public import StackBound.Strong.Data
public import StackBound.Strong.Part108
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row448 : checkRows check 448 1 := by
  unfold checkRows
  decide +kernel
theorem row449 : checkRows check 449 1 := by
  unfold checkRows
  decide +kernel
theorem row450 : checkRows check 450 1 := by
  unfold checkRows
  decide +kernel
theorem row451 : checkRows check 451 1 := by
  unfold checkRows
  decide +kernel

theorem chunk112 : checkRows check 448 4 :=
  (@join check 448 2 2 (@join check 448 1 1 row448
  row449)
  (@join check 450 1 1 row450
  row451))

end StackBound.Strong
