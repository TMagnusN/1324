module

public import StackBound.Strong.Data
public import StackBound.Strong.Part071
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row300 : checkRows check 300 1 := by
  unfold checkRows
  decide +kernel
theorem row301 : checkRows check 301 1 := by
  unfold checkRows
  decide +kernel
theorem row302 : checkRows check 302 1 := by
  unfold checkRows
  decide +kernel
theorem row303 : checkRows check 303 1 := by
  unfold checkRows
  decide +kernel

theorem chunk75 : checkRows check 300 4 :=
  (@join check 300 2 2 (@join check 300 1 1 row300
  row301)
  (@join check 302 1 1 row302
  row303))

end StackBound.Strong
