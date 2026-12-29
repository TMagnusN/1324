module

public import StackBound.Strong.Data
public import StackBound.Strong.Part107
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row444 : checkRows check 444 1 := by
  unfold checkRows
  decide +kernel
theorem row445 : checkRows check 445 1 := by
  unfold checkRows
  decide +kernel
theorem row446 : checkRows check 446 1 := by
  unfold checkRows
  decide +kernel
theorem row447 : checkRows check 447 1 := by
  unfold checkRows
  decide +kernel

theorem chunk111 : checkRows check 444 4 :=
  (@join check 444 2 2 (@join check 444 1 1 row444
  row445)
  (@join check 446 1 1 row446
  row447))

end StackBound.Strong
