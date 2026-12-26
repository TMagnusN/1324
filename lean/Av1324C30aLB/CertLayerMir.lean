module

public import Av1324C30aLB.CertSmallDualData
public import Av1324C30aLB.Chunks

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false
open Chunks

lemma cert_mir_0 : checkMirrorPairing 0 (rhoTableData.getD 0 []) (rhoMirTableData.getD 0 []) (mirLocsData.getD 0 []) = true := by decide +kernel

lemma cert_mir_1 : checkMirrorPairing 1 (rhoTableData.getD 1 []) (rhoMirTableData.getD 1 []) (mirLocsData.getD 1 []) = true := by decide +kernel

lemma cert_mir_2 : checkMirrorPairing 2 (rhoTableData.getD 2 []) (rhoMirTableData.getD 2 []) (mirLocsData.getD 2 []) = true := by decide +kernel

lemma cert_mir_3 : checkMirrorPairing 3 (rhoTableData.getD 3 []) (rhoMirTableData.getD 3 []) (mirLocsData.getD 3 []) = true := by decide +kernel

lemma cert_mir_4 : checkMirrorPairing 4 (rhoTableData.getD 4 []) (rhoMirTableData.getD 4 []) (mirLocsData.getD 4 []) = true := by decide +kernel

lemma cert_mir_5 : checkMirrorPairing 5 (rhoTableData.getD 5 []) (rhoMirTableData.getD 5 []) (mirLocsData.getD 5 []) = true := by decide +kernel

lemma cert_mir_6 : checkMirrorPairing 6 (rhoTableData.getD 6 []) (rhoMirTableData.getD 6 []) (mirLocsData.getD 6 []) = true := by decide +kernel

lemma cert_mir_7 : checkMirrorPairing 7 (rhoTableData.getD 7 []) (rhoMirTableData.getD 7 []) (mirLocsData.getD 7 []) = true := by decide +kernel

lemma cert_mir_8 : checkMirrorPairing 8 (rhoTableData.getD 8 []) (rhoMirTableData.getD 8 []) (mirLocsData.getD 8 []) = true := by
  unfold checkMirrorPairing
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine finishEvery (n := 1430) ?_ (by decide +kernel)
  refine joinEvery (n := 512) (m := 918) ?_ ?_
  · as_aux_lemma =>
      unfold every
      decide +kernel
  · refine joinEvery (n := 512) (m := 406) ?_ ?_
    · as_aux_lemma =>
        unfold every
        decide +kernel
    · as_aux_lemma =>
        unfold every
        decide +kernel

end Av1324C30aLB
