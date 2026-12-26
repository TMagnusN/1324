-- Excerpt adapted from G. Du, c30a-stanley-wilf-constant at b227b23e26819b0e8fba53c41370b9c02cdedbef.
-- Apache-2.0. Unused material omitted. See C30aV2/LICENSE and NOTICE.
module

public import C30aV2.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Av1324C30aUB


theorem avoids213_symm {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (h : Avoids213 σ (fun _ => True)) : Avoids213 σ.symm (fun _ => True) := by
  intro a b c hab hbc _ _ _ ⟨hba, hac⟩
  exact h (σ.symm b) (σ.symm a) (σ.symm c) hba hac trivial trivial trivial
    ⟨by simpa using hab, by simpa using hbc⟩

theorem avoids132_symm {m : ℕ} {τ : Equiv.Perm (Fin m)}
    (h : Avoids132 τ (fun _ => True)) : Avoids132 τ.symm (fun _ => True) := by
  intro a b c hab hbc _ _ _ ⟨hac, hcb⟩
  exact h (τ.symm a) (τ.symm c) (τ.symm b) hac hcb trivial trivial trivial
    ⟨by simpa using hab, by simpa using hbc⟩

end Av1324C30aUB
