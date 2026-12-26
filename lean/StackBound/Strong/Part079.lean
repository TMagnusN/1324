module

public import StackBound.Strong.Data
public import StackBound.Strong.Part075
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row316 : checkRows check 316 1 := by
  unfold checkRows
  decide +kernel
theorem row317 : checkRows check 317 1 := by
  unfold checkRows
  decide +kernel
theorem row318 : checkRows check 318 1 := by
  unfold checkRows
  decide +kernel
theorem row319 : checkRows check 319 1 := by
  unfold checkRows
  decide +kernel

theorem chunk79 : checkRows check 316 4 :=
  (@join check 316 2 2 (@join check 316 1 1 row316
  row317)
  (@join check 318 1 1 row318
  row319))

end StackBound.Strong
