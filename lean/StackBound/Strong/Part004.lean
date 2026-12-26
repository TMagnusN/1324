module

public import StackBound.Strong.Data
public import StackBound.Strong.Part000
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row16 : checkRows check 16 1 := by
  unfold checkRows
  decide +kernel
theorem row17 : checkRows check 17 1 := by
  unfold checkRows
  decide +kernel
theorem row18 : checkRows check 18 1 := by
  unfold checkRows
  decide +kernel
theorem row19 : checkRows check 19 1 := by
  unfold checkRows
  decide +kernel

theorem chunk4 : checkRows check 16 4 :=
  (@join check 16 2 2 (@join check 16 1 1 row16
  row17)
  (@join check 18 1 1 row18
  row19))

end StackBound.Strong
