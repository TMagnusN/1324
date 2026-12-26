module

public import Av1324C30aLB.KeyData
public import Av1324C30aLB.Chunks

@[expose] public section
set_option Elab.async false
namespace Av1324C30aLB.Keys
open Chunks

lemma tagOK1 : keyRow1 = generated tagTab 0 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK2 : keyRow2 = generated tagTab 1 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK3 : keyRow3 = generated tagTab 2 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK4 : keyRow4 = generated tagTab 3 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK5 : keyRow5 = generated tagTab 4 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK6 : keyRow6 = generated tagTab 5 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK7 : keyRow7 = generated tagTab 6 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma tagOK8 : keyRow8 = generated tagTab 7 := by
  apply beq_iff_eq.mp
  decide +kernel

def expectedTags := generated tagTab 8

lemma lastTags0 : same keyRow9 expectedTags 0 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags1 : same keyRow9 expectedTags 512 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags2 : same keyRow9 expectedTags 1024 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags3 : same keyRow9 expectedTags 1536 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags4 : same keyRow9 expectedTags 2048 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags5 : same keyRow9 expectedTags 2560 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags6 : same keyRow9 expectedTags 3072 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags7 : same keyRow9 expectedTags 3584 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags8 : same keyRow9 expectedTags 4096 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags9 : same keyRow9 expectedTags 4608 254 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma lastTags_combined : (keyRow9 == expectedTags) = true :=
  finishSame (n := 4862) (@joinSame _ keyRow9 expectedTags 0 2560 2302 (@joinSame _ keyRow9 expectedTags 0 1024 1536 (@joinSame _ keyRow9 expectedTags 0 512 512 lastTags0
    lastTags1)
    (@joinSame _ keyRow9 expectedTags 1024 512 1024 lastTags2
    (@joinSame _ keyRow9 expectedTags 1536 512 512 lastTags3
    lastTags4)))
    (@joinSame _ keyRow9 expectedTags 2560 1024 1278 (@joinSame _ keyRow9 expectedTags 2560 512 512 lastTags5
    lastTags6)
    (@joinSame _ keyRow9 expectedTags 3584 512 766 lastTags7
    (@joinSame _ keyRow9 expectedTags 4096 512 254 lastTags8
    lastTags9)))) (by decide +kernel) (by decide +kernel)

lemma tagOK9 : keyRow9 = generated tagTab 8 :=
  beq_iff_eq.mp lastTags_combined

theorem tagLink : List.Forall₂ (fun f t => tag f = t) (canonForests 9) keyRow9 := by
  have checks : ∀ k, k < 9 → tagTab.getD (k+1) [] = generated tagTab k := by
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tagOK1
    · exact tagOK2
    · exact tagOK3
    · exact tagOK4
    · exact tagOK5
    · exact tagOK6
    · exact tagOK7
    · exact tagOK8
    · exact tagOK9
  exact tag_table tagTab (n:=9) rfl checks _ le_rfl

def flatR := sources.flatten
def tagged := keyRow9.zipWith (fun t r => (t.1,r)) (rhoTableData.getD 9 [])
def query := ((keyRow9.zip (rhoMirTableData.getD 9 [])).zip (mirLocsData.getD 9 []))
def hit := ask sources

lemma tableOK0 : same flatR tagged 0 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK1 : same flatR tagged 512 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK2 : same flatR tagged 1024 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK3 : same flatR tagged 1536 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK4 : same flatR tagged 2048 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK5 : same flatR tagged 2560 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK6 : same flatR tagged 3072 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK7 : same flatR tagged 3584 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK8 : same flatR tagged 4096 512 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK9 : same flatR tagged 4608 254 := by
  unfold same
  apply beq_iff_eq.mp
  decide +kernel

lemma tableOK_combined : (flatR == tagged) = true :=
  finishSame (n := 4862) (@joinSame _ flatR tagged 0 2560 2302 (@joinSame _ flatR tagged 0 1024 1536 (@joinSame _ flatR tagged 0 512 512 tableOK0
    tableOK1)
    (@joinSame _ flatR tagged 1024 512 1024 tableOK2
    (@joinSame _ flatR tagged 1536 512 512 tableOK3
    tableOK4)))
    (@joinSame _ flatR tagged 2560 1024 1278 (@joinSame _ flatR tagged 2560 512 512 tableOK5
    tableOK6)
    (@joinSame _ flatR tagged 3584 512 766 tableOK7
    (@joinSame _ flatR tagged 4096 512 254 tableOK8
    tableOK9)))) (by decide +kernel) (by decide +kernel)

lemma queryOK0 : every query hit 0 512 := by
  unfold every
  decide +kernel

lemma queryOK1 : every query hit 512 512 := by
  unfold every
  decide +kernel

lemma queryOK2 : every query hit 1024 512 := by
  unfold every
  decide +kernel

lemma queryOK3 : every query hit 1536 512 := by
  unfold every
  decide +kernel

lemma queryOK4 : every query hit 2048 512 := by
  unfold every
  decide +kernel

lemma queryOK5 : every query hit 2560 512 := by
  unfold every
  decide +kernel

lemma queryOK6 : every query hit 3072 512 := by
  unfold every
  decide +kernel

lemma queryOK7 : every query hit 3584 512 := by
  unfold every
  decide +kernel

lemma queryOK8 : every query hit 4096 512 := by
  unfold every
  decide +kernel

lemma queryOK9 : every query hit 4608 254 := by
  unfold every
  decide +kernel

lemma queryOK_combined : query.all hit = true :=
  finishEvery (n := 4862) (@joinEvery _ query hit 0 2560 2302 (@joinEvery _ query hit 0 1024 1536 (@joinEvery _ query hit 0 512 512 queryOK0
    queryOK1)
    (@joinEvery _ query hit 1024 512 1024 queryOK2
    (@joinEvery _ query hit 1536 512 512 queryOK3
    queryOK4)))
    (@joinEvery _ query hit 2560 1024 1278 (@joinEvery _ query hit 2560 512 512 queryOK5
    queryOK6)
    (@joinEvery _ query hit 3584 512 766 queryOK7
    (@joinEvery _ query hit 4096 512 254 queryOK8
    queryOK9)))) (by decide +kernel)

theorem finishMirror {P : PlaneForest → Int → Prop}
    (h : List.Forall₂ P (canonForests 9) (rhoTableData.getD 9 [])) :
    List.Forall₂ (fun f v => P f.mirror v) (canonForests 9) (rhoMirTableData.getD 9 []) :=
  mirror (pages := sources) (I := mirLocsData.getD 9 []) tagLink h
    (beq_iff_eq.mp tableOK_combined) (by decide +kernel) queryOK_combined

end Av1324C30aLB.Keys
