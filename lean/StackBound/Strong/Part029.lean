module

public import StackBound.Strong.Data
public import StackBound.Strong.Part025
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row116 : checkRows check 116 1 := by
  unfold checkRows
  decide +kernel
theorem row117 : checkRows check 117 1 := by
  unfold checkRows
  decide +kernel
theorem row118 : checkRows check 118 1 := by
  unfold checkRows
  decide +kernel
theorem row119 : checkRows check 119 1 := by
  unfold checkRows
  decide +kernel

theorem chunk29 : checkRows check 116 4 :=
  (@join check 116 2 2 (@join check 116 1 1 row116
  row117)
  (@join check 118 1 1 row118
  row119))

end StackBound.Strong
