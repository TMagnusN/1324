module

public import StackBound.Strong.Data
public import StackBound.Strong.Part151
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row620 : checkRows check 620 1 := by
  unfold checkRows
  decide +kernel
theorem row621 : checkRows check 621 1 := by
  unfold checkRows
  decide +kernel
theorem row622 : checkRows check 622 1 := by
  unfold checkRows
  decide +kernel
theorem row623 : checkRows check 623 1 := by
  unfold checkRows
  decide +kernel

theorem chunk155 : checkRows check 620 4 :=
  (@join check 620 2 2 (@join check 620 1 1 row620
  row621)
  (@join check 622 1 1 row622
  row623))

end StackBound.Strong
