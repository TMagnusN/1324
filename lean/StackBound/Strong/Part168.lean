module

public import StackBound.Strong.Data
public import StackBound.Strong.Part164
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row672 : checkRows check 672 1 := by
  unfold checkRows
  decide +kernel
theorem row673 : checkRows check 673 1 := by
  unfold checkRows
  decide +kernel
theorem row674 : checkRows check 674 1 := by
  unfold checkRows
  decide +kernel
theorem row675 : checkRows check 675 1 := by
  unfold checkRows
  decide +kernel

theorem chunk168 : checkRows check 672 4 :=
  (@join check 672 2 2 (@join check 672 1 1 row672
  row673)
  (@join check 674 1 1 row674
  row675))

end StackBound.Strong
