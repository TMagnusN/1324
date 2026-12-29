module

public import StackBound.Strong.Data
public import StackBound.Strong.Part168
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row688 : checkRows check 688 1 := by
  unfold checkRows
  decide +kernel
theorem row689 : checkRows check 689 1 := by
  unfold checkRows
  decide +kernel
theorem row690 : checkRows check 690 1 := by
  unfold checkRows
  decide +kernel
theorem row691 : checkRows check 691 1 := by
  unfold checkRows
  decide +kernel

theorem chunk172 : checkRows check 688 4 :=
  (@join check 688 2 2 (@join check 688 1 1 row688
  row689)
  (@join check 690 1 1 row690
  row691))

end StackBound.Strong
