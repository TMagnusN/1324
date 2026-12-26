module

public import StackBound.PackedCore
public import StackBound.Sparse

@[expose] public section
namespace StackBound.Packing
open Machine

/-- A local bound on a digit suffices. Everything above it disappears modulo B^(j+1). -/
lemma digit_law {x j B C : ℕ} (hb : 0 < B) (hc : digit B j x < C) :
    digit B j x * B^j ≤ x % B^(j+1) ∧ x % B^(j+1) ≤ C * B^j := by
  rw [Nat.mod_pow_succ]
  unfold digit at *
  have lt := Nat.mod_lt x (pow_pos hb j)
  have h := Nat.mul_le_mul_left (B^j) hc
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm C, Nat.mul_comm (x / B^j % B)]
  exact ⟨Nat.le_add_left _ _, (Nat.add_le_add_right lt.le _).trans (by rw [Nat.add_comm]; exact h)⟩

local notation "EdgeIdx" => ℕ × ℕ

lemma gather_mono {f g : EdgeIdx → ℕ} (E : List EdgeIdx) (h : ∀ e ∈ E, f e ≤ g e) :
    gather f E ≤ gather g E := by
  induction E with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [gather,gather]
    exact Nat.add_le_add (h _ (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma mod_mix (B : ℕ) (c X : EdgeIdx → ℕ) (E : List EdgeIdx) :
    gather (fun e => c e * X e) E % B =
    gather (fun e => c e * (X e % B)) E % B := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    rw [gather, gather, Nat.add_mod, ih,
        Nat.add_mod (c e * (X e % B)), Nat.mul_mod (c e) (X e),
        Nat.mul_mod (c e) (X e % B), Nat.mod_mod]

lemma packed_ge (B C j : ℕ) (c X : EdgeIdx → ℕ) (E : List EdgeIdx)
    (hb : 0 < B) (hc : ∀ e ∈ E, digit B j (X e) < C) (hsmall : gather c E * C < B) :
    gather (fun e => c e * digit B j (X e)) E ≤ digit B j (gather (fun e => c e * X e) E) := by
  let Z := fun e => c e * (X e % B^(j+1))
  have h :
      gather (fun e => c e * digit B j (X e)) E * B^j ≤ gather Z E ∧
      gather Z E ≤ gather c E * C * B^j := by
    clear hsmall
    induction E with
    | nil => simp [gather]
    | cons e es ih =>
      have u := digit_law hb (hc e (by simp))
      obtain ⟨h₁,h₂⟩ := ih fun x hx => hc x (by simp [hx])
      rw [gather,gather,gather, Nat.add_mul,Nat.add_mul _ _ C,Nat.add_mul]
      constructor
      · apply Nat.add_le_add _ h₁
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ u.1
      · apply Nat.add_le_add _ h₂
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ u.2
  have noWrap : gather Z E < B^(j+1) := by
    rw [pow_succ', Nat.mul_comm B]
    exact lt_of_le_of_lt h.2 (by rw [Nat.mul_comm _ B]; exact Nat.mul_lt_mul_of_pos_right hsmall (pow_pos hb _))
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← pow_succ,mod_mix]
  change _ ≤ gather Z E % B^(j+1) / B^j
  rw [Nat.mod_eq_of_lt noWrap]
  exact (Nat.le_div_iff_mul_le (pow_pos hb _)).mpr h.1


variable {M : Machine} {E : Routes} {P : Packing} {num div : ℕ}

def Lines (M : Machine) (E : Routes) (P : Packing) (num div : ℕ) : Prop :=
  ∀ s, s < M.states → ∀ i, i < M.size true → ∀ j, j < M.size false → line M E P num div s i j

lemma blockDigit (h : Lines M E P num div) (b : Bool) (s i j : ℕ)
    (hs : s < M.states) (hi : i < M.size b) (hj : j < M.size (!b)) :
    (if b then P.vector s i j else P.vector s j i) = digit P.base j (P.data b s i) ∧
    digit P.base j (P.data b s i) < P.bound := by
  unfold Lines line at h
  cases b
  · have r := h s hs j hj i hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at r
    exact ⟨r.1.1.1.1, r.1.1.1.1 ▸ r.1.1.1.2⟩
  · have r := h s hs i hi j hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at r
    exact ⟨rfl,r.1.1.1.2⟩

lemma upper (cfg : config M E P) (h : Lines M E P num div) (b : Bool)
    (s i j : ℕ) (hi : i < M.size b) (hj : j < M.size (!b)) :
    M.sparse E P.vector b s (if b then i else j) (if b then j else i)
      ≤ digit P.base j (mix M E P.data b s i) := by
  simp only [config,Bool.and_eq_true,decide_eq_true_eq] at cfg
  have hb := cfg.1.1.1.1.1.1.1
  have hc := cfg.1.1.1.1.1.1.2
  have hind : indices M E b := by cases b; exact cfg.1.1.2; exact cfg.1.1.1.2
  have hsmall : small M E P b := by cases b; exact cfg.2; exact cfg.1.2
  simp only [indices,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hind
  simp only [small,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hsmall
  let X := fun e : EdgeIdx => if M.move b s e.1 < M.states then
    P.data b (M.move b s e.1) e.2 else 0
  have hd (e) (he : e ∈ E b i) : digit P.base j (X e) < P.bound := by
    unfold X
    split
    · rename_i hlt
      exact (blockDigit h b _ _ _ hlt (hind i hi e he) hj).2
    · simpa [digit] using hc
  have hm := packed_ge P.base P.bound j (fun e => M.coeff e.1) X (E b i) hb hd (hsmall i hi)
  have hmix : mix M E P.data b s i = gather (fun e => M.coeff e.1 * X e) (E b i) := by
    unfold mix
    congr 1
    funext e
    simp [X,mul_ite]
  rw [hmix]
  refine le_trans ?_ hm
  unfold sparse
  have ht : (if b then (if b then i else j) else (if b then j else i)) = i := by
    cases b <;> rfl
  rw [ht]
  apply gather_mono
  intro e he
  unfold contribution X
  dsimp only
  by_cases lt : M.move b s e.1 < M.states
  · have ha := (blockDigit h b _ _ _ lt (hind i hi e he) hj).1
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,ite_eq_left lt] at ha ⊢ <;>
      rw [ha]
  · simp [lt]

theorem sound (hm : M.valid) (cfg : config M E P) (hn : 0 < num) (hd : 0 < div)
    (check : (List.range M.states).all (test M E P num div)) : Verified M P.vector num div := by
  have h : Lines M E P num div := by
    simpa only [Lines,test,List.all_eq_true,List.mem_range] using check
  have c := cfg
  simp only [config,Bool.and_eq_true] at c
  apply verified_of_sparse hm c.1.1.1.1.1.2 c.1.1.1.1.2 hn hd
  simp only [sparseState,List.all_eq_true,List.mem_range]
  intro s hs i hi j hj
  have ha := Nat.mul_le_mul_left div (upper cfg h true s i j hi hj)
  have hb := Nat.mul_le_mul_left div (upper cfg h false s j i hj hi)
  have hh := h s hs i hi j hj
  simp only [line,testRow,Bool.and_eq_true,decide_eq_true_eq] at hh ⊢
  have hsum := Nat.add_le_add ha hb
  exact ⟨⟨hh.1.1.2,lt_of_le_of_lt hsum hh.1.2⟩,
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
      (lt_of_lt_of_le hh.2 (Nat.pow_le_pow_left (Nat.sub_le_sub_left hsum _) _))⟩

end StackBound.Packing

