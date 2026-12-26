module

public import Av1324C30aLB.Tilt.Average
public import Av1324C30aLB.CertSmallCheck

@[expose] public section
namespace Av1324C30aLB.Tilt
noncomputable section

def premium : ℝ := 93 / 10000000

def Occ (p : Domino) := countRightSib chain p.1

lemma occ_range (T : PlaneForest) : 0 ≤ countRightSib chain T ∧ countRightSib chain T ≤ T.size := by
  exact ⟨sumRightSib_nonneg (fun _ => by split <;> norm_num) T,
    sumRightSib_le_size (fun _ => by split <;> norm_num) T⟩

lemma occ_sum {w : ℝ} (hw0 : 0 < w) (hw : w < 1/2) :
    Summable (fun p => domWeight w p * Occ p) ∧
    (∑' p : Domino, domWeight w p * (countRightSib chain p.1 + countRightSib chain p.2.mirror)) =
      2 * ∑' p, domWeight w p * Occ p := by
  have hfull := (domWeight_mul_size_tsum hw0 hw).1
  have h1 : Summable (fun p => domWeight w p * Occ p) := by
    apply Summable.of_nonneg_of_le _ _ hfull
    · intro p; exact mul_nonneg (domWeight_nonneg hw0 p) (occ_range p.1).1
    · intro p; refine mul_le_mul_of_nonneg_left ((occ_range p.1).2.trans ?_) (domWeight_nonneg hw0 p)
      exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have h2 : Summable (fun p => domWeight w p * countRightSib chain p.2.mirror) := by
    apply Summable.of_nonneg_of_le _ _ hfull
    · intro p; exact mul_nonneg (domWeight_nonneg hw0 p) (occ_range p.2.mirror).1
    · intro p
      refine mul_le_mul_of_nonneg_left ((occ_range p.2.mirror).2.trans ?_) (domWeight_nonneg hw0 p)
      rw [PlaneForest.size_mirror]
      exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  refine ⟨h1,?_⟩
  unfold Occ at h1 ⊢
  simp_rw [mul_add]
  rw [h1.tsum_add h2,domWeight_tsum_mirror (countRightSib chain),two_mul]

/-- Read the size-two chain directly from the checked density table. -/
theorem chain_density :
    ∃ wc : ℝ, wc < 1/2 ∧ ∀ w : ℝ, wc < w → w < 1/2 →
      premium * S2_re w ≤ bonus * ∑' p, domWeight w p * Occ p := by
  have htab := (forall₂_iff_get.mp (cert_smallRhoMir_sound 2 (by decide))).2 0
    (by decide +kernel) (by decide +kernel)
  have hf : (canonForests 2)[0]'(by decide +kernel) = chain := by decide +kernel
  have hmir : chain.mirror = chain := by simp [chain,leaf,PNode.mirror,PlaneForest.mirror]
  rw [hf,hmir] at htab
  have hval : (2912/100000 : ℝ) ≤ rhoDom ^ chain.size *
      ((5/9:ℝ) * (evalS (OF_coeff qRho chain) (3/2)).toReal +
        (1/6:ℝ) * evalDerivRe (OF_coeff qRho chain) (3/2)) := by
    refine le_trans ?_ htab.2
    norm_num [S_REAL,S_INT,rhoMirTableData,rhoMirTableDataR2,rhoMirTableDataR2_0,List.getD]
  obtain ⟨wc,hwc0,hwc1,h⟩ := prop_small_density chain htab.1.2.2 (1/100000) (by norm_num)
  refine ⟨wc,hwc1,?_⟩
  intro w hw0 hw
  have hwpos := lt_trans hwc0 hw0
  have h2 : 0 < S2_re w := by
    rw [S2_re_eq hwpos hw]
    have : 0 < 1 - 2*w := by linarith
    positivity
  have hx := h w hw0 hw
  have he : (2911/100000:ℝ) ≤
      (∑' p : Domino, domWeight w p * (countRightSib chain p.1 + countRightSib chain p.2.mirror)) /
      S2_re w := by
    refine le_trans ?_ hx
    change _ ≤ rhoDom ^ chain.size * ((5/9:ℝ) * (evalS (OF_coeff qRho chain) (3/2)).toReal +
      (1/6:ℝ) * evalDerivRe (OF_coeff qRho chain) (3/2)) - 1/100000
    linarith only [hval]
  rw [(occ_sum hwpos hw).2] at he
  unfold premium bonus
  linarith only [(le_div_iff₀ h2).mp he,h2]

end
end Av1324C30aLB.Tilt
