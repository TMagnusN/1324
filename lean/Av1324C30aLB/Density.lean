-- Adapted from G. Du (2026), c30a-stanley-wilf-constant, 4252e532c3b7e68a44d83e863c1b9caf77ea06ec.
-- Apache-2.0. Regenerated for new parameters, table dimensions and Lean 4.37.1. See NOTICE.
module

public import Av1324C30aLB.DominoDensity

@[expose] public section

namespace Av1324C30aLB

noncomputable section

structure DensityPoint where
  parameter : ℝ
  rootLo : ℝ
  rootHi : ℝ
  gLo : ℝ
  gHi : ℝ

/-- Endpoints of the two intervals required by the domino density theorem. -/
def sample (i : Fin 7) : DensityPoint :=
  match i.val with
  | 0 => ⟨53 / 200, 5449382270943 / 10000000000000, 170293195967 / 312500000000,
      935342075427 / 10000000000000, 233835518857 / 2500000000000⟩
  | 1 => ⟨133 / 500, 5464479509593 / 10000000000000, 2732239754797 / 5000000000000,
      950667966173 / 10000000000000, 475333983087 / 5000000000000⟩
  | 2 => ⟨63 / 200, 304634255737 / 500000000000, 6092685114741 / 10000000000000,
      303914905989 / 2000000000000, 759787264973 / 5000000000000⟩
  | 3 => ⟨79 / 250, 6103452431431 / 10000000000000, 762931553929 / 1250000000000,
      764150223221 / 5000000000000, 1528300446443 / 10000000000000⟩
  | 4 => ⟨373 / 1000, 165072188307 / 250000000000, 6602887532281 / 10000000000000,
      1904605050971 / 10000000000000, 476151262743 / 2500000000000⟩
  | 5 => ⟨187 / 500, 330489240441 / 500000000000, 6609784808821 / 10000000000000,
      1909487981081 / 10000000000000, 954743990541 / 5000000000000⟩
  | _ => ⟨91 / 200, 6978756332147 / 10000000000000, 1744689083037 / 2500000000000,
      2171876174161 / 10000000000000, 1085938087081 / 5000000000000⟩

def AWeightVal (i : Fin 7) : ℝ :=
  match i.val with
  | 0 => 14090311721 / 25000000000
  | 1 => 47784726443 / 50000000000
  | 2 => 1626558113 / 25000000000
  | 3 => 5280037 / 1250000000
  | 4 => 436606623 / 50000000000
  | 5 => 28386897 / 6250000000
  | _ => 26576037 / 100000000000

def lamVal (i : Fin 7) : ℝ :=
  let p := (sample i).parameter
  let h := hFun rhoDom p
  let w := 1 + h / (1 - rhoDom * (1 + p) ^ 2)
  (h / w ^ 2) / rhoDom

def muHiVal (i : Fin 7) : ℝ :=
  let s := sample i
  let p := s.parameter
  let h := hFun rhoDom p
  let e := 1 - rhoDom * (1 + p) ^ 2
  let w := 1 + h / e
  let u := h / w ^ 2
  let d := (1 - p ^ 2) * w / e
  let c := 1 / 3 + 4 / 9 * u * d
  let slope := 4 / 9 - 16 / 27 * u * d
  let dg := (4 / 9 * u - slope * s.gLo) / (c - 2 * s.gHi)
  let vLo := (1 / 2 - 4 / 9 * s.rootHi) / (1 / 3 - s.gLo)
  let vHi := (1 / 2 - 4 / 9 * s.rootLo) / (1 / 3 - s.gHi)
  let dv := (1 + 16 / 27 * s.rootHi - (4 / 9 - dg) * vLo) / (1 / 3 - s.gHi)
  5 / 9 * (1 / 2 + s.gHi * vHi) + 1 / 6 * (1 + dg * vHi + s.gHi * dv)

def DensityCondition (i : Fin 7) : Prop :=
  0 < lamVal i ∧ lamVal i < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 / 2 ∧ ∀ w : ℝ, w₀ < w → w < 1 / 2 →
      (∑' q : PlaneForest × PlaneForest,
        domWeight w q * (Lambda (lamVal i) q.1 + Lambda (lamVal i) q.2.mirror)) /
        S2_re w ≤ muHiVal i + ε

/-- Validate the two brackets at each sample using the same list of hypotheses. -/
theorem density_at_sample (i : Fin 7) : DensityCondition i := by
  unfold DensityCondition
  refine prop_density (p := (sample i).parameter)
    (tV0_lo := (sample i).rootLo) (tV0_hi := (sample i).rootHi)
    (g_lo := (sample i).gLo) (g_hi := (sample i).gHi)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals fin_cases i <;> norm_num [sample, hFun, bFun, rhoDom]

end
end Av1324C30aLB
