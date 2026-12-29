module

public import StackBound.Limit
public import StackBound.Strong

@[expose] public section
namespace StackBound
open Av1324C30aUB Filter
open scoped Topology

theorem improved_upper : TargetBound (12477359 / 1000000 : ℝ) :=
  Strong.verified.target

theorem upper_limit :
    Tendsto roots atTop (𝓝 C30) ∧ 0 < C30 ∧ C30 ≤ (12477359 / 1000000 : ℝ) ∧
    ∀ n : ℕ, S n ≤ C30^n :=
  limit_bound (by norm_num) improved_upper

theorem upper_all (n : ℕ) :
    (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤
      (12477359 / 1000000 : ℝ)^n :=
  (upper_limit.2.2.2 n).trans (pow_le_pow_left₀ upper_limit.2.1.le upper_limit.2.2.1 n)

end StackBound
