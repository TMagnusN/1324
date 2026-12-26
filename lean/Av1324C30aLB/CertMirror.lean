module

public import Av1324C30aLB.CertKeys
public import Av1324C30aLB.CertSmallDualData
public import Av1324C30aLB.Mirror9
public import Av1324C30aLB.Mirror10

@[expose] public section

namespace Av1324C30aLB.Keys

theorem finishMirror9 {P : PlaneForest → Int → Prop}
    (h : List.Forall₂ P (canonForests 9) (rhoTableData.getD 9 [])) :
    List.Forall₂ (fun f v => P f.mirror v) (canonForests 9) (rhoMirTableData.getD 9 []) :=
  finish (tags 9 (by decide)) h built9 matched9

theorem finishMirror10 {P : PlaneForest → Int → Prop}
    (h : List.Forall₂ P (canonForests 10) (rhoTableData.getD 10 [])) :
    List.Forall₂ (fun f v => P f.mirror v) (canonForests 10) (rhoMirTableData.getD 10 []) :=
  finish (tags 10 (by decide)) h built10 matched10

end Av1324C30aLB.Keys
