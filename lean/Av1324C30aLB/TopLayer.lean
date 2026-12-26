-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. This distribution uses new bound parameters and targets Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.SmallForestCheck

@[expose] public section
namespace Av1324C30aLB

/-- The generating function of an appended node factors as a product.
At every level only the shifted terms need pointwise checks. -/
def rollProducts (D : Int) (Y R : List (List Int)) : Bool :=
  (List.range 10).all fun m =>
    (List.range 8).all fun k => (List.range (m+1)).all fun j =>
      (R.getD j []).getD k 0 * (Y.getD (m-j) []).getD k 0 ≤
        (Y.getD (m+1) []).getD k 0 * D

def rawZero (a : WLNode) : Option Int :=
  if 0 < a.fv.1 then some (cdiv ((a.fpts.getD 0 ivZero).2 * S_INT) a.fv.1) else none

def checkRaw (w : List (List WLNode)) (ys : List (List Int)) (m : Nat) :=
  (ys.getD m []).map some == (w.getD m []).map rawZero

def checkScale (n : Nat) (large small : Int) (X Y : List (List Int)) : Bool :=
  (List.range n).all fun i => (List.range 8).all fun k =>
    (X.getD i []).getD k 0 * small ≤ (Y.getD i []).getD k 0 * large

theorem scale_bound {n : Nat} {large small : Int} {X Y : List (List Int)}
    (h : checkScale n large small X Y = true) (hl : 0 < large) (hs : 0 < small)
    {i : Nat} (hi : i < n) (k : Fin 8) {val : ℝ}
    (hu : val ≤ ((X.getD i []).getD k.val 0 : ℝ) / large) :
    val ≤ ((Y.getD i []).getD k.val 0 : ℝ) / small := by
  simp only [checkScale, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  apply hu.trans
  rw [div_le_div_iff₀ (by exact_mod_cast hl) (by exact_mod_cast hs)]
  exact_mod_cast h i hi k.val k.isLt

/-- Only the distinguished evaluation is needed for the individual savings. -/
def topEntry (a b : WLNode) : Option Int :=
  let v := ivMulNonneg a.fv b.fv
  let y := ivMulNonneg (a.fpts.getD 0 ivZero) (b.fpts.getD 0 ivZero)
  if 0 < v.1 then some (cdiv (y.2 * S_INT) v.1) else none

def topEntries (W R : List (List WLNode)) :=
  (List.range 10).flatMap fun j =>
    (R.getD j []).flatMap fun a => (W.getD (9-j) []).map fun b => topEntry a b

private theorem ratio_product {x y : ℝ} {a b c D : Int} (hD : 0 < D)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) (hx : x ≤ (a : ℝ) / D) (hy : y ≤ (b : ℝ) / D)
    (h : a*b ≤ c*D) : x*y ≤ (c : ℝ) / D := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine (mul_le_mul hx hy hyn (hxn.trans hx)).trans ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hd hd) hd, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd.le

private theorem restore_list {A : Type} {P : A → Int → Prop} {F : List A} {Y : List Int}
    (h : List.Forall₂ (fun f t => ∀ v, t = some v → P f v) F (Y.map some)) :
    List.Forall₂ P F Y := by
  induction Y generalizing F with
  | nil => cases h; exact .nil
  | cons a ys ih =>
    cases h with
    | cons hp hs => exact .cons (hp a rfl) (ih hs)

theorem smallWL_scaled_sound {q v : ℝ} {pts : Fin 8 → ℝ} {P : WLParams} {DEN_Y : Int}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hqv : q * v < 1) (hrv : (1 - q)⁻¹ < v)
    (hpts0 : pts ⟨0, by omega⟩ = (1 - q)⁻¹)
    (hpts_rng : ∀ k : Fin 8, k.val ≠ 0 → (1 - q)⁻¹ < pts k ∧ pts k < v)
    (hD : 0 < DEN_Y) (hP : WLParamsOk q v pts P)
    (wlTable rlTable : List (List WLNode)) (Ysmall YRsmall y0Table : List (List Int))
    (hwl0 : wlTable.getD 0 [] = [wlNilNode])
    (hrl : ∀ m ≤ 9, checkRLTableStep P wlTable rlTable m = true)
    (hwl : ∀ m, 1 ≤ m → m ≤ 9 → checkWLTableStep wlTable rlTable m = true)
    (hbase : checkNodesYBound DEN_Y (wlTable.getD 0 []) (Ysmall.getD 0 []) = true)
    (hYR : ∀ m ≤ 9, checkNodesYBound DEN_Y (rlTable.getD m []) (YRsmall.getD m []) = true)
    (hy0 : ∀ m ≤ 9, checkRaw wlTable y0Table m = true)
    (hprod : rollProducts DEN_Y Ysmall YRsmall = true)
    (htop : (y0Table.getD 10 []).map some = topEntries wlTable rlTable) :
    (∀ F : PlaneForest, F.size ≤ 10 → ∀ k : Fin 8,
      Y_pt (wCoeff q F) (pts k) v ≤ ((Ysmall.getD F.size []).getD k.val 0 : ℝ) / (DEN_Y : ℝ)) ∧
    (∀ F : PlaneForest, F.size ≤ 9 → ∀ k : Fin 8,
      Y_pt (R_coeff q (wCoeff q F)) (pts k) v ≤ ((YRsmall.getD F.size []).getD k.val 0 : ℝ) / (DEN_Y : ℝ)) ∧
    (∀ m ≤ 10, List.Forall₂ (fun (F : PlaneForest) (y0 : Int) => Y_pt (wCoeff q F) (1 - q)⁻¹ v ≤ (y0 : ℝ) / S_REAL)
      (canonForests m) (y0Table.getD m [])) := by
  have hmain : ∀ m ≤ 9,
      List.Forall₂ (WLNodeOk q v pts (10 - m) ∘ wCoeff q) (canonForests m) (wlTable.getD m []) ∧
      List.Forall₂ (WLNodeOk q v pts (9 - m) ∘ fun F => R_coeff q (wCoeff q F)) (canonForests m) (rlTable.getD m []) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hwl_m : List.Forall₂ (WLNodeOk q v pts (10 - m) ∘ wCoeff q) (canonForests m) (wlTable.getD m []) := by
        cases m with
        | zero =>
          rw [hwl0, canonForests]
          exact List.Forall₂.cons (R := WLNodeOk q v pts 10 ∘ wCoeff q) (wlNilNode_sound hq0 hq1) List.Forall₂.nil
        | succ m' =>
          have hstep : wlTable.getD (m' + 1) [] = (List.range (m' + 1)).flatMap fun mL =>
              (rlTable.getD mL []).flatMap fun ndL =>
                (wlTable.getD (m' - mL) []).map fun ndC => mulWLNode ndL ndC (9 - m') := by
            have h := hwl (m' + 1) (by omega) hm
            unfold checkWLTableStep at h
            simpa only [Nat.add_sub_cancel, show 10 - (m' + 1) = 9 - m' by omega] using beq_iff_eq.mp h
          rw [hstep, canonForests_succ]
          refine forall₂_flatMap_range fun mL hmL => ?_
          have hL := (ih mL (by omega) (by omega)).2
          have hC := (ih (m' - mL) (by omega) (by omega)).1
          refine forall₂_flatMap hL fun L ndL hRL => ?_
          refine forall₂_map hC fun C ndC hWC => ?_
          have hRL' : WLNodeOk q v pts (10 - (m' + 1)) (R_coeff q (wCoeff q L)) ndL :=
            ⟨hRL.1, hRL.2.1, hRL.2.2.1, hRL.2.2.2.1, fun d hd => hRL.2.2.2.2 d (by omega)⟩
          have hWC' : WLNodeOk q v pts (10 - (m' + 1)) (wCoeff q C) ndC :=
            ⟨hWC.1, hWC.2.1, hWC.2.2.1, hWC.2.2.2.1, fun d hd => hWC.2.2.2.2 d (by omega)⟩
          have hmul := mulWLNode_sound hq0 hq1 hrv hpts0 hpts_rng hRL' hWC'
          have heq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
            funext fun l => wCoeff_appendNode hq0 hq1 L C l
          simpa [Function.comp_def, heq] using hmul
      refine ⟨hwl_m, ?_⟩
      have hrl_m : rlTable.getD m [] = (wlTable.getD m []).map (fun nd => applyRWL P nd (9 - m)) := by
        have h := hrl m hm
        unfold checkRLTableStep at h
        exact beq_iff_eq.mp h
      rw [hrl_m]
      refine forall₂_map_right hwl_m fun F nd hnd => ?_
      have hnd' : WLNodeOk q v pts ((9 - m) + 1) (wCoeff q F) nd := by
        rwa [show (9 - m) + 1 = 10 - m by omega]
      exact applyRWL_sound hq0 hq1 hqv hrv hpts0 hpts_rng hP (by omega) hnd'
  have smallR : ∀ F : PlaneForest, F.size ≤ 9 → ∀ k : Fin 8,
      Y_pt (R_coeff q (wCoeff q F)) (pts k) v ≤ ((YRsmall.getD F.size []).getD k.val 0 : ℝ) / (DEN_Y : ℝ) := by
    intro F hsz k
    rcases exists_of_forall₂_left (hmain F.size hsz).2 (mem_canonForests F) with ⟨nd, hmem, hnd⟩
    have hall := List.all_eq_true.mp (hYR F.size hsz) nd hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
    exact ypt_le_of_iv_check hD (hnd.2.2.2.1 k).1 ENNReal.toReal_nonneg hnd.2.1 hall.1 (hall.2 k.val k.isLt)
  have regular : ∀ n ≤ 10, ∀ F : PlaneForest, F.size = n → ∀ k : Fin 8,
      Y_pt (wCoeff q F) (pts k) v ≤ ((Ysmall.getD n []).getD k.val 0 : ℝ) / (DEN_Y : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn F hs k
      by_cases h0 : n = 0
      · rw [h0]
        have he : F.size = 0 := by omega
        rcases exists_of_forall₂_left (hmain 0 (by omega)).1
          (by rw [← he]; exact mem_canonForests F) with ⟨nd, hmem, hnd⟩
        have hall := List.all_eq_true.mp hbase nd hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
        exact ypt_le_of_iv_check hD (hnd.2.2.2.1 k).1 ENNReal.toReal_nonneg hnd.2.1 hall.1 (hall.2 k.val k.isLt)
      obtain rfl | ⟨L,C,rfl⟩ := PlaneForest.eq_nil_or_appendNode F
      · simp at hs; omega
      rw [PlaneForest.size_appendNode] at hs
      have heq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
        funext fun i => wCoeff_appendNode hq0 hq1 L C i
      have prod : Y_pt (wCoeff q (L.appendNode C)) (pts k) v =
          Y_pt (R_coeff q (wCoeff q L)) (pts k) v * Y_pt (wCoeff q C) (pts k) v := by
        unfold Y_pt
        rw [heq, evalS_convENN, evalS_convENN, ENNReal.toReal_mul, ENNReal.toReal_mul]
        ring
      rw [prod]
      refine ratio_product hD (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (smallR L (by omega) k) (ih C.size (by omega) (by omega) C rfl k) ?_
      simp only [rollProducts, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hprod
      have hp := hprod (n-1) (by omega) k.val k.isLt L.size (by omega)
      rwa [show n - 1 - L.size = C.size by omega, show n - 1 + 1 = n by omega] at hp
  refine ⟨fun F hF => regular _ hF F rfl, smallR, ?_⟩
  intro m hm
  by_cases hle6 : m ≤ 9
  · refine restore_list ?_
    have hr := beq_iff_eq.mp (hy0 m hle6)
    rw [hr]
    refine forall₂_map_right (hmain m hle6).1 fun F nd hnd y hy => ?_
    unfold rawZero at hy
    split at hy
    · rename_i hv
      cases hy
      have hzero := (hnd.2.2.2.1 ⟨0,by omega⟩).1
      rw [hpts0] at hzero
      exact ypt_le_cdiv_S hzero hnd.2.1 hv ENNReal.toReal_nonneg
    · contradiction
  · have : m = 10 := by omega
    subst m
    refine restore_list ?_
    rw [htop, topEntries, canonForests_succ 9]
    refine forall₂_flatMap_range fun j hj => ?_
    refine forall₂_flatMap (hmain j (by omega)).2 fun L a hL => ?_
    refine forall₂_map (hmain (9-j) (by omega)).1 fun C b hC => ?_
    intro y hy
    unfold topEntry at hy
    dsimp only at hy
    split at hy
    · rename_i hv
      cases hy
      have heq : wCoeff q (L.appendNode C) = convENN (R_coeff q (wCoeff q L)) (wCoeff q C) :=
        funext fun i => wCoeff_appendNode hq0 hq1 L C i
      have hL0 := (hL.2.2.2.1 ⟨0,by omega⟩)
      have hC0 := (hC.2.2.2.1 ⟨0,by omega⟩)
      rw [hpts0] at hL0 hC0
      unfold Y_pt
      rw [heq, evalS_convENN, evalS_convENN, ENNReal.toReal_mul, ENNReal.toReal_mul]
      exact ypt_le_cdiv_S (ivMem_mulNonneg hL0.1 hC0.1 hL0.2 hC0.2)
        (ivMem_mulNonneg hL.2.1 hC.2.1 hL.2.2.1 hC.2.2.1) hv
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · contradiction

end Av1324C30aLB
