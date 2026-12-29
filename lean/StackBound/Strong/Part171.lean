module

public import StackBound.Strong.Data
public import StackBound.Strong.Part167
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row684 : checkRows check 684 1 := by
  unfold checkRows
  decide +kernel
theorem row685 : checkRows check 685 1 := by
  unfold checkRows
  decide +kernel
theorem row686 : checkRows check 686 1 := by
  unfold checkRows
  decide +kernel
theorem row687 : checkRows check 687 1 := by
  unfold checkRows
  decide +kernel

theorem chunk171 : checkRows check 684 4 :=
  (@join check 684 2 2 (@join check 684 1 1 row684
  row685)
  (@join check 686 1 1 row686
  row687))

end StackBound.Strong
