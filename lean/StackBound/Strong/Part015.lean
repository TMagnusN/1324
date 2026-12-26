module

public import StackBound.Strong.Data
public import StackBound.Strong.Part011
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row60 : checkRows check 60 1 := by
  unfold checkRows
  decide +kernel
theorem row61 : checkRows check 61 1 := by
  unfold checkRows
  decide +kernel
theorem row62 : checkRows check 62 1 := by
  unfold checkRows
  decide +kernel
theorem row63 : checkRows check 63 1 := by
  unfold checkRows
  decide +kernel

theorem chunk15 : checkRows check 60 4 :=
  (@join check 60 2 2 (@join check 60 1 1 row60
  row61)
  (@join check 62 1 1 row62
  row63))

end StackBound.Strong
