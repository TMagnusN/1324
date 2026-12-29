module

public import StackBound.Strong.Data
public import StackBound.Strong.Part124
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row512 : checkRows check 512 1 := by
  unfold checkRows
  decide +kernel
theorem row513 : checkRows check 513 1 := by
  unfold checkRows
  decide +kernel
theorem row514 : checkRows check 514 1 := by
  unfold checkRows
  decide +kernel
theorem row515 : checkRows check 515 1 := by
  unfold checkRows
  decide +kernel

theorem chunk128 : checkRows check 512 4 :=
  (@join check 512 2 2 (@join check 512 1 1 row512
  row513)
  (@join check 514 1 1 row514
  row515))

end StackBound.Strong
