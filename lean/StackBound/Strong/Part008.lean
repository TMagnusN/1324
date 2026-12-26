module

public import StackBound.Strong.Data
public import StackBound.Strong.Part004
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row32 : checkRows check 32 1 := by
  unfold checkRows
  decide +kernel
theorem row33 : checkRows check 33 1 := by
  unfold checkRows
  decide +kernel
theorem row34 : checkRows check 34 1 := by
  unfold checkRows
  decide +kernel
theorem row35 : checkRows check 35 1 := by
  unfold checkRows
  decide +kernel

theorem chunk8 : checkRows check 32 4 :=
  (@join check 32 2 2 (@join check 32 1 1 row32
  row33)
  (@join check 34 1 1 row34
  row35))

end StackBound.Strong
