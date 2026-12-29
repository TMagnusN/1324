module

public import StackBound.Strong.Data
public import StackBound.Strong.Part092
@[expose] public section
set_option Elab.async false
namespace StackBound.Strong

theorem row384 : checkRows check 384 1 := by
  unfold checkRows
  decide +kernel
theorem row385 : checkRows check 385 1 := by
  unfold checkRows
  decide +kernel
theorem row386 : checkRows check 386 1 := by
  unfold checkRows
  decide +kernel
theorem row387 : checkRows check 387 1 := by
  unfold checkRows
  decide +kernel

theorem chunk96 : checkRows check 384 4 :=
  (@join check 384 2 2 (@join check 384 1 1 row384
  row385)
  (@join check 386 1 1 row386
  row387))

end StackBound.Strong
