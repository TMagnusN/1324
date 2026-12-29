module

public import StackBound.Strong.Data
public import StackBound.Strong.Part185
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row756 : checkRows check 756 1 := by
  unfold checkRows
  decide +kernel
theorem row757 : checkRows check 757 1 := by
  unfold checkRows
  decide +kernel
theorem row758 : checkRows check 758 1 := by
  unfold checkRows
  decide +kernel
theorem row759 : checkRows check 759 1 := by
  unfold checkRows
  decide +kernel

theorem chunk189 : checkRows check 756 4 :=
  (@join check 756 2 2 (@join check 756 1 1 row756
  row757)
  (@join check 758 1 1 row758
  row759))

end StackBound.Strong
