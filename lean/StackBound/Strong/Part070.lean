module

public import StackBound.Strong.Data
public import StackBound.Strong.Part066
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row280 : checkRows check 280 1 := by
  unfold checkRows
  decide +kernel
theorem row281 : checkRows check 281 1 := by
  unfold checkRows
  decide +kernel
theorem row282 : checkRows check 282 1 := by
  unfold checkRows
  decide +kernel
theorem row283 : checkRows check 283 1 := by
  unfold checkRows
  decide +kernel

theorem chunk70 : checkRows check 280 4 :=
  (@join check 280 2 2 (@join check 280 1 1 row280
  row281)
  (@join check 282 1 1 row282
  row283))

end StackBound.Strong
