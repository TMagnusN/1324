-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. See lean/Av1324C30aLB/LICENSE and lean/NOTICE.
-- The density estimates are retained. A paired entropy inequality replaces the
-- pointwise Jensen step and allows a smaller zActual than the test value z.
module

public import Av1324C30aLB.Tilt.Linear

@[expose] public section
namespace Av1324C30aLB.Tilt

theorem domino_jensen_contradiction
    {q z zActual v Bv c : ℝ}
    (hq : 0 < q) (hq' : q < 1/2) (hqv : q*v < 1) (hv : (1-q)⁻¹ < v)
    (hk : 263/250 ≤ factor q v) (hboost : z ≤ zActual*(1+premium))
    (hz0 : 0 < z) (hBv0 : 0 < Bv) (hc0 : 0 < c)
    (hZ_fin : Z_enn zActual (q*(1-q)) v ≠ ⊤)
    {E : ℕ} (A_w lam mu_hi : Fin E → ℝ) (hA_nn : ∀ i, 0 ≤ A_w i)
    (hlam_rng : ∀ i, 0 ≤ lam i ∧ lam i < 1)
    (smallF : Finset PlaneForest) (deltaF rho_lo : PlaneForest → ℝ) (hdelta_nn : ∀ F ∈ smallF, 0 ≤ deltaF F)
    (hM_bound : ∀ T : PlaneForest,
      (M_enn (q*(1-q)) v T.mirror ≠ ⊤) ∧ 0 < (M_enn (q*(1-q)) v T.mirror).toReal ∧
      Real.log (M_enn (q*(1-q)) v T.mirror).toReal ≥
        (T.size : ℝ) * Real.log (Bv * (1 + c)) -
        (∑ i : Fin E, A_w i * Lambda (lam i) T) +
        ∑ F ∈ smallF, deltaF F * countRightSib F.mirror T)
    (hExp_dens : ∀ i : Fin E, ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
        (∑' q : PlaneForest × PlaneForest, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) / S2_re w ≤
          mu_hi i + ε)
    (hSmall_dens : ∀ F ∈ smallF, ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
        rho_lo F - ε ≤
          (∑' q : PlaneForest × PlaneForest, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) / S2_re w)
    (hmargin : (∑ i : Fin E, A_w i * mu_hi i) - (∑ F ∈ smallF, deltaF F * rho_lo F) <
      Real.log (z * Bv * (1 + c) / rhoDom)) :
    False := by
  set α : ℝ := Real.log (z * Bv * (1 + c) / rhoDom)
  set M_net : ℝ := (∑ i : Fin E, A_w i * mu_hi i) - (∑ F ∈ smallF, deltaF F * rho_lo F)
  set δ : ℝ := (α - M_net) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set W_sum : ℝ := (∑ i : Fin E, A_w i) + (∑ F ∈ smallF, deltaF F) + 1
  have hW_sum_pos : 0 < W_sum := by
    have h1 : 0 ≤ ∑ i : Fin E, A_w i := Finset.sum_nonneg fun i _ => hA_nn i
    have h2 : 0 ≤ ∑ F ∈ smallF, deltaF F := Finset.sum_nonneg hdelta_nn
    dsimp only [W_sum]; linarith
  set ε₀ : ℝ := δ / W_sum
  have hε₀_pos : 0 < ε₀ := div_pos hδ_pos hW_sum_pos
  have hw_exp : ∃ wE : ℝ, wE < 1 / 2 ∧ ∀ i : Fin E, ∀ w : ℝ, wE < w → w < 1 / 2 →
      (∑' q, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) / S2_re w ≤ mu_hi i + ε₀ := by
    choose w0 _ hw0_lt hw0_bd using fun i : Fin E => hExp_dens i ε₀ hε₀_pos
    let S := Finset.univ.image w0
    by_cases hE : S.Nonempty
    · refine ⟨S.max' hE, ?_, fun i w hw1 hw2 => hw0_bd i w (lt_of_le_of_lt (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hw1) hw2⟩
      rcases Finset.mem_image.mp (Finset.max'_mem S hE) with ⟨i, _, hi⟩
      rw [← hi]; exact hw0_lt i
    · refine ⟨0, by norm_num, fun i => ?_⟩
      exact absurd ⟨w0 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ hE
  have hw_small : ∃ wS : ℝ, wS < 1 / 2 ∧ ∀ F ∈ smallF, ∀ w : ℝ, wS < w → w < 1 / 2 →
      rho_lo F - ε₀ ≤ (∑' q, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) / S2_re w := by
    choose w0 _ hw0_lt hw0_bd using fun F (hF : F ∈ smallF) => hSmall_dens F hF ε₀ hε₀_pos
    let S := smallF.attach.image (fun x => w0 x.1 x.2)
    by_cases hne : S.Nonempty
    · refine ⟨S.max' hne, ?_, fun F hF w hw1 hw2 =>
        hw0_bd F hF w (lt_of_le_of_lt (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_attach smallF ⟨F, hF⟩))) hw1) hw2⟩
      rcases Finset.mem_image.mp (Finset.max'_mem S hne) with ⟨⟨F, hF⟩, _, hi⟩
      rw [← hi]; exact hw0_lt F hF
    · refine ⟨0, by norm_num, fun F hF => ?_⟩
      exact absurd ⟨w0 F hF, Finset.mem_image_of_mem _ (Finset.mem_attach smallF ⟨F, hF⟩)⟩ hne
  rcases hw_exp with ⟨wE, hwE_lt, hwE_bd⟩
  rcases hw_small with ⟨wS, hwS_lt, hwS_bd⟩
  set Z_re : ℝ := (Z_enn zActual (q*(1-q)) v).toReal
  have hZ_nn : 0 ≤ Z_re := ENNReal.toReal_nonneg
  set B_tar : ℝ := 2 * (Z_re / δ + 1)
  have hB_pos : 0 < B_tar := by positivity
  obtain ⟨wc,hwc,hchain⟩ := chain_density
  set w_cut : ℝ := max (max (max (1 / 4 : ℝ) wc) (max wE wS)) (1 / 2 - δ / (2 * B_tar))
  have hw_cut_lt : w_cut < 1 / 2 := by
    dsimp only [w_cut]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨max_lt (by norm_num) hwc, max_lt hwE_lt hwS_lt⟩, by
      have : 0 < δ / (2 * B_tar) := by positivity
      linarith⟩
  set w : ℝ := (w_cut + 1 / 2) / 2
  have hw_gt_cut : w_cut < w := by dsimp only [w]; linarith
  have hw_lt : w < 1 / 2 := by dsimp only [w]; linarith
  have hw_gt_quarter : (1 / 4 : ℝ) < w := lt_of_le_of_lt
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hw_gt_cut
  have hw_gt_C : wc < w := lt_of_le_of_lt
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hw_gt_cut
  have hw0 : 0 < w := by linarith
  have hw_gt_E : wE < w := lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hw_gt_cut
  have hw_gt_S : wS < w := lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hw_gt_cut
  have h1m2w_lt : 1 - 2 * w < δ / B_tar := by
    have h1 : 1 / 2 - δ / (2 * B_tar) < w := lt_of_le_of_lt (le_max_right _ _) hw_gt_cut
    have h2 : 2 * (δ / (2 * B_tar)) = δ / B_tar := by ring_nf
    linarith only [h1, h2]
  let G : PlaneForest × PlaneForest → ℝ := fun q =>
    (∑ i : Fin E, A_w i * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) -
    (∑ F ∈ smallF, deltaF F * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror))
  have hS2_pos : 0 < S2_re w := by
    rw [S2_re_eq hw0 hw_lt]
    have h1m2 : 0 < 1 - 2 * w := by linarith
    positivity
  have hsum_L_pair : ∀ i : Fin E, Summable (fun q => domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) := by
    intro i
    have hsum_sz := (domWeight_mul_size_tsum hw0 hw_lt).1
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (domWeight_nonneg hw0 q)
      (add_nonneg (sumRightSib_nonneg (fun _ => pow_nonneg (hlam_rng i).1 _) q.1)
        (sumRightSib_nonneg (fun _ => pow_nonneg (hlam_rng i).1 _) q.2.mirror))) (fun q => ?_) hsum_sz
    have h1 := sumRightSib_le_size (g := fun F => lam i ^ F.size) (fun F => pow_le_one₀ (hlam_rng i).1 (le_of_lt (hlam_rng i).2)) q.1
    have h2 := sumRightSib_le_size (g := fun F => lam i ^ F.size) (fun F => pow_le_one₀ (hlam_rng i).1 (le_of_lt (hlam_rng i).2)) q.2.mirror
    rw [PlaneForest.size_mirror] at h2
    have hle : Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror ≤ ((q.1.size + q.2.size : ℕ) : ℝ) := by
      unfold Lambda; push_cast; linarith
    exact mul_le_mul_of_nonneg_left hle (domWeight_nonneg hw0 q)
  have hsum_C_pair : ∀ F ∈ smallF, Summable (fun q => domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) := by
    intro F _
    have hsum_sz := (domWeight_mul_size_tsum hw0 hw_lt).1
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (domWeight_nonneg hw0 q)
      (add_nonneg (sumRightSib_nonneg (fun _ => by split_ifs <;> norm_num) q.1)
        (sumRightSib_nonneg (fun _ => by split_ifs <;> norm_num) q.2.mirror))) (fun q => ?_) hsum_sz
    have h1 := sumRightSib_le_size (g := fun F₀ => if F₀ = F.mirror then 1 else 0) (fun _ => by split_ifs <;> norm_num) q.1
    have h2 := sumRightSib_le_size (g := fun F₀ => if F₀ = F.mirror then 1 else 0) (fun _ => by split_ifs <;> norm_num) q.2.mirror
    rw [PlaneForest.size_mirror] at h2
    have hle : countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror ≤ ((q.1.size + q.2.size : ℕ) : ℝ) := by
      unfold countRightSib; push_cast; linarith
    exact mul_le_mul_of_nonneg_left hle (domWeight_nonneg hw0 q)
  have hsum_G : Summable (fun q => domWeight w q * G q) := by
    have hrew : (fun q => domWeight w q * G q) =
        fun q => (∑ i : Fin E, A_w i * (domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror))) -
                 (∑ F ∈ smallF, deltaF F * (domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror))) := by
      funext q; dsimp only [G]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
    rw [hrew]
    exact (summable_sum fun i _ => (hsum_L_pair i).mul_left (A_w i)).sub
      (summable_sum fun F hF => (hsum_C_pair F hF).mul_left (deltaF F))
  have hEG_div_S2 : (∑' q, domWeight w q * G q) / S2_re w ≤ M_net + δ := by
    have hG_eq : (∑' q, domWeight w q * G q) =
        (∑ i : Fin E, A_w i * ∑' q, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) -
        (∑ F ∈ smallF, deltaF F * ∑' q, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) := by
      have hrew : (fun q => domWeight w q * G q) =
          fun q => (∑ i : Fin E, A_w i * (domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror))) -
                   (∑ F ∈ smallF, deltaF F * (domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror))) := by
        funext q; dsimp only [G]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
      rw [hrew, (summable_sum fun i _ => (hsum_L_pair i).mul_left (A_w i)).tsum_sub
          (summable_sum fun F hF => (hsum_C_pair F hF).mul_left (deltaF F)),
          Summable.tsum_finsetSum (fun i _ => (hsum_L_pair i).mul_left (A_w i)),
          Summable.tsum_finsetSum (fun F hF => (hsum_C_pair F hF).mul_left (deltaF F))]
      congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; rw [tsum_mul_left])
    rw [hG_eq, sub_div]
    simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
    have h1 : (∑ i : Fin E, A_w i * (∑' q, domWeight w q * (Lambda (lam i) q.1 + Lambda (lam i) q.2.mirror)) / S2_re w) ≤
        (∑ i : Fin E, A_w i * mu_hi i) + (∑ i : Fin E, A_w i) * ε₀ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_div_assoc]
      have hbd := hwE_bd i w hw_gt_E hw_lt
      have := mul_le_mul_of_nonneg_left hbd (hA_nn i); linarith
    have h2 : (∑ F ∈ smallF, deltaF F * rho_lo F) - (∑ F ∈ smallF, deltaF F) * ε₀ ≤
        ∑ F ∈ smallF, deltaF F * (∑' q, domWeight w q * (countRightSib F.mirror q.1 + countRightSib F.mirror q.2.mirror)) / S2_re w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun F hF => ?_
      rw [mul_div_assoc]
      have hbd := hwS_bd F hF w hw_gt_S hw_lt
      have := mul_le_mul_of_nonneg_left hbd (hdelta_nn F hF); linarith
    have h3 : ((∑ i : Fin E, A_w i) + (∑ F ∈ smallF, deltaF F)) * ε₀ ≤ δ := by
      have hle : (∑ i : Fin E, A_w i) + (∑ F ∈ smallF, deltaF F) ≤ W_sum := by dsimp only [W_sum]; linarith
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hε₀_pos)
      dsimp only [ε₀] at this ⊢; rw [mul_div_cancel₀ _ (ne_of_gt hW_sum_pos)] at this; exact this
    dsimp only [M_net]; linarith
  have hscore : ∀ p : Domino,
      ((p.1.size + p.2.size : ℕ) : ℝ) * Real.log (Bv * (1 + c)) - G p ≤
        Real.log (M_enn (q*(1-q)) v p.1.mirror).toReal +
          Real.log (M_enn (q*(1-q)) v p.2).toReal := by
    intro p
    have h1 := (hM_bound p.1).2.2
    have h2 := (hM_bound p.2.mirror).2.2
    rw [PlaneForest.mirror_mirror, PlaneForest.size_mirror] at h2
    dsimp only [G]
    simp only [mul_add,Finset.sum_add_distrib,Nat.cast_add] at h1 h2 ⊢
    linarith only [h1,h2]
  have estimate := linear_bound hq hq' hqv hv hk hboost hz0
    (show 0 < Bv * (1+c) by positivity) hδ_pos hw0 hw_lt hZ_fin
    (fun T => ⟨(hM_bound T).1,(hM_bound T).2.1⟩) G hsum_G hscore (hchain w hw_gt_C hw_lt)
  have hfinite : δ * S2_re w ≤ Z_re / δ := by
    have h2 := (div_le_iff₀ hS2_pos).mp hEG_div_S2
    rw [← mul_assoc z Bv (1+c)] at estimate
    change (α - δ) * S2_re w ≤ _ + Z_re / δ at estimate
    dsimp only [δ] at h2 estimate ⊢
    linarith only [h2,estimate]
  have hlow : B_tar / 2 < δ * S2_re w := by
    rw [S2_re_eq hw0 hw_lt]
    have hb : 1 - 2*w > 0 := by linarith
    have hnum : 1/2 < 2*w*(1+w)^3*(1+4*w) := by
      have h1 : (1:ℝ) < (1+w)^3 := one_lt_pow₀ (by linarith only [hw0]) (by norm_num)
      have h2 : (1:ℝ) < (1+w)^3 * (1+4*w) := one_lt_mul_of_lt_of_le h1 (by linarith)
      have h3 := mul_lt_mul_of_pos_left h2 (show 0 < 2*w by positivity)
      linarith only [h3,hw_gt_quarter]
    rw [← mul_div_assoc,lt_div_iff₀ hb]
    linarith only [(lt_div_iff₀ hB_pos).mp h1m2w_lt,mul_lt_mul_of_pos_left hnum hδ_pos]
  dsimp only [B_tar] at hlow
  linarith only [hfinite,hlow]

end Av1324C30aLB.Tilt
