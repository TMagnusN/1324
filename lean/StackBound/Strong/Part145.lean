module

public import StackBound.Strong.Data
public import StackBound.Strong.Part141
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row580 : checkRows check 580 1 := by
  unfold checkRows
  decide +kernel
theorem row581 : checkRows check 581 1 := by
  unfold checkRows
  decide +kernel
theorem row582 : checkRows check 582 1 := by
  unfold checkRows
  decide +kernel
theorem row583 : checkRows check 583 1 := by
  unfold checkRows
  decide +kernel

theorem chunk145 : checkRows check 580 4 :=
  (@join check 580 2 2 (@join check 580 1 1 row580
  row581)
  (@join check 582 1 1 row582
  row583))

end StackBound.Strong
