module

public import StackBound.Strong.Data
public import StackBound.Strong.Part032
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row144 : checkRows check 144 1 := by
  unfold checkRows
  decide +kernel
theorem row145 : checkRows check 145 1 := by
  unfold checkRows
  decide +kernel
theorem row146 : checkRows check 146 1 := by
  unfold checkRows
  decide +kernel
theorem row147 : checkRows check 147 1 := by
  unfold checkRows
  decide +kernel

theorem chunk36 : checkRows check 144 4 :=
  (@join check 144 2 2 (@join check 144 1 1 row144
  row145)
  (@join check 146 1 1 row146
  row147))

end StackBound.Strong
