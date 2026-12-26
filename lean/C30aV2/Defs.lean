-- Excerpt adapted from G. Du, c30a-stanley-wilf-constant at b227b23e26819b0e8fba53c41370b9c02cdedbef.
-- Apache-2.0. Unused material omitted. See C30aV2/LICENSE and NOTICE.
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Av1324C30aUB

def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    ¬ (σ i < σ k ∧ σ k < σ j ∧ σ j < σ l)

instance instDecidableAvoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  @Fintype.decidableForallFintype _ _ (fun _ =>
    @Fintype.decidableForallFintype _ _ (fun _ =>
      @Fintype.decidableForallFintype _ _ (fun _ =>
        @Fintype.decidableForallFintype _ _ (fun _ =>
          inferInstance) _) _) _) _

def Avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → P i → P j → P k →
    ¬ (σ i < σ k ∧ σ k < σ j)

def Avoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → P i → P j → P k →
    ¬ (σ j < σ i ∧ σ i < σ k)

instance instDecidableAvoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [hP : DecidablePred P] :
    Decidable (Avoids132 σ P) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j =>
      @Fintype.decidableForallFintype _ _ (fun k =>
        haveI := hP i; haveI := hP j; haveI := hP k; inferInstance) _) _) _

instance instDecidableAvoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [hP : DecidablePred P] :
    Decidable (Avoids213 σ P) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j =>
      @Fintype.decidableForallFintype _ _ (fun k =>
        haveI := hP i; haveI := hP j; haveI := hP k; inferInstance) _) _) _

abbrev Av1324 (n : ℕ) : Type :=
  { σ : Equiv.Perm (Fin n) // Avoids1324 σ }

abbrev Av213 (k : ℕ) : Type :=
  { σ : Equiv.Perm (Fin k) // Avoids213 σ (fun _ => True) }

abbrev Av132 (m : ℕ) : Type :=
  { τ : Equiv.Perm (Fin m) // Avoids132 τ (fun _ => True) }

instance instFintypeAv1324 (n : ℕ) : Fintype (Av1324 n) := Subtype.fintype _
instance instFintypeAv213 (k : ℕ) : Fintype (Av213 k) := Subtype.fintype _
instance instFintypeAv132 (m : ℕ) : Fintype (Av132 m) := Subtype.fintype _

def Domino (n : ℕ) : Type :=
  { pk : Equiv.Perm (Fin n) × Fin (n + 1) //
    Avoids1324 pk.1 ∧
    Avoids132 pk.1 (fun i => (pk.1 i).val < pk.2.val) ∧
    Avoids213 pk.1 (fun i => pk.2.val ≤ (pk.1 i).val) }

instance instFintypeDomino (n : ℕ) : Fintype (Domino n) :=
  Subtype.fintype (fun pk : Equiv.Perm (Fin n) × Fin (n + 1) =>
    Avoids1324 pk.1 ∧
    Avoids132 pk.1 (fun i => (pk.1 i).val < pk.2.val) ∧
    Avoids213 pk.1 (fun i => pk.2.val ≤ (pk.1 i).val))

instance instDecidableEqDomino (n : ℕ) : DecidableEq (Domino n) :=
  Subtype.instDecidableEq

def TargetBound (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤ C * B ^ n

end Av1324C30aUB
