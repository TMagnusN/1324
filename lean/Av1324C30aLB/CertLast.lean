module
public import Av1324C30aLB.CertSmallWLData
public import Av1324C30aLB.CertSmallDualData
public import Av1324C30aLB.Chunks

@[expose] public section
set_option Elab.async false
namespace Av1324C30aLB
open Chunks

def lastWL : List (Iv × List Iv) :=
  (List.range 9).flatMap fun mL =>
    (rlTableData.getD mL []).flatMap fun ndL =>
      (wlTableData.getD (8 - mL) []).map fun ndC =>
        (ivMulNonneg ndL.fv ndC.fv,
         (List.range 8).map fun k => ivMulNonneg (ndL.fpts.getD k ivZero) (ndC.fpts.getD k ivZero))

def lastP (p : Iv × List Iv) : Bool :=
  0 < p.1.1 &&
  (List.range 8).all fun k =>
    (p.2.getD k ivZero).2 * 1000000000 ≤ ((YsmallData.getD 9 []).getD k 0) * p.1.1

def referenceY := y0TableData.getD 9 []
def computedY := lastWL.map fun p => cdiv ((p.2.getD 0 ivZero).2 * S_INT) p.1.1

def referenceRho := rhoTableData.getD 9 []
def computedRho :=
  (List.range 9).flatMap fun mL =>
    (ofRTableData.getD mL []).flatMap fun ndL =>
      (wcTableData.getD (8 - mL) []).map fun ndC =>
        let gw := dMulIv (ndL.v0, ndL.v1) (ndC.v0, ndC.v1)
        rhoLoOfDual 9 gw.1 gw.2

lemma wlOK0 : every lastWL lastP 0 512 := by
  unfold every
  decide +kernel

lemma wlOK1 : every lastWL lastP 512 512 := by
  unfold every
  decide +kernel

lemma wlOK2 : every lastWL lastP 1024 512 := by
  unfold every
  decide +kernel

lemma wlOK3 : every lastWL lastP 1536 512 := by
  unfold every
  decide +kernel

lemma wlOK4 : every lastWL lastP 2048 512 := by
  unfold every
  decide +kernel

lemma wlOK5 : every lastWL lastP 2560 512 := by
  unfold every
  decide +kernel

lemma wlOK6 : every lastWL lastP 3072 512 := by
  unfold every
  decide +kernel

lemma wlOK7 : every lastWL lastP 3584 512 := by
  unfold every
  decide +kernel

lemma wlOK8 : every lastWL lastP 4096 512 := by
  unfold every
  decide +kernel

lemma wlOK9 : every lastWL lastP 4608 254 := by
  unfold every
  decide +kernel

lemma wlOK_combined : lastWL.all lastP = true :=
  finishEvery (n := 4862) (@joinEvery _ lastWL lastP 0 2560 2302 (@joinEvery _ lastWL lastP 0 1024 1536 (@joinEvery _ lastWL lastP 0 512 512 wlOK0
    wlOK1)
    (@joinEvery _ lastWL lastP 1024 512 1024 wlOK2
    (@joinEvery _ lastWL lastP 1536 512 512 wlOK3
    wlOK4)))
    (@joinEvery _ lastWL lastP 2560 1024 1278 (@joinEvery _ lastWL lastP 2560 512 512 wlOK5
    wlOK6)
    (@joinEvery _ lastWL lastP 3584 512 766 wlOK7
    (@joinEvery _ lastWL lastP 4096 512 254 wlOK8
    wlOK9)))) (by decide +kernel)

lemma yOK0 : same referenceY computedY 0 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK1 : same referenceY computedY 512 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK2 : same referenceY computedY 1024 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK3 : same referenceY computedY 1536 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK4 : same referenceY computedY 2048 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK5 : same referenceY computedY 2560 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK6 : same referenceY computedY 3072 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK7 : same referenceY computedY 3584 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK8 : same referenceY computedY 4096 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK9 : same referenceY computedY 4608 254 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma yOK_combined : (referenceY == computedY) = true :=
  finishSame (n := 4862) (@joinSame _ referenceY computedY 0 2560 2302 (@joinSame _ referenceY computedY 0 1024 1536 (@joinSame _ referenceY computedY 0 512 512 yOK0
    yOK1)
    (@joinSame _ referenceY computedY 1024 512 1024 yOK2
    (@joinSame _ referenceY computedY 1536 512 512 yOK3
    yOK4)))
    (@joinSame _ referenceY computedY 2560 1024 1278 (@joinSame _ referenceY computedY 2560 512 512 yOK5
    yOK6)
    (@joinSame _ referenceY computedY 3584 512 766 yOK7
    (@joinSame _ referenceY computedY 4096 512 254 yOK8
    yOK9)))) (by decide +kernel) (by decide +kernel)

lemma rhoOK0 : same referenceRho computedRho 0 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK1 : same referenceRho computedRho 512 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK2 : same referenceRho computedRho 1024 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK3 : same referenceRho computedRho 1536 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK4 : same referenceRho computedRho 2048 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK5 : same referenceRho computedRho 2560 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK6 : same referenceRho computedRho 3072 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK7 : same referenceRho computedRho 3584 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK8 : same referenceRho computedRho 4096 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK9 : same referenceRho computedRho 4608 254 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma rhoOK_combined : (referenceRho == computedRho) = true :=
  finishSame (n := 4862) (@joinSame _ referenceRho computedRho 0 2560 2302 (@joinSame _ referenceRho computedRho 0 1024 1536 (@joinSame _ referenceRho computedRho 0 512 512 rhoOK0
    rhoOK1)
    (@joinSame _ referenceRho computedRho 1024 512 1024 rhoOK2
    (@joinSame _ referenceRho computedRho 1536 512 512 rhoOK3
    rhoOK4)))
    (@joinSame _ referenceRho computedRho 2560 1024 1278 (@joinSame _ referenceRho computedRho 2560 512 512 rhoOK5
    rhoOK6)
    (@joinSame _ referenceRho computedRho 3584 512 766 rhoOK7
    (@joinSame _ referenceRho computedRho 4096 512 254 rhoOK8
    rhoOK9)))) (by decide +kernel) (by decide +kernel)

lemma cert_wl_last : checkWLLast 1000000000 wlTableData rlTableData
    (YsmallData.getD 9 []) (y0TableData.getD 9 []) = true := by
  change (lastWL.all lastP && (referenceY == computedY)) = true
  rw [wlOK_combined,yOK_combined]
  rfl

lemma cert_rho_last : checkRhoLast ofRTableData wcTableData (rhoTableData.getD 9 []) = true :=
  rhoOK_combined

end Av1324C30aLB
