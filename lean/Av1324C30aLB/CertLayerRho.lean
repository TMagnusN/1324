module

public import Av1324C30aLB.ForestViewsDual
public import Av1324C30aLB.ForestViewsRho

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_rhoS_0 : checkRhoSmall ofTableData rhoTableData 0 = true := by decide +kernel

lemma cert_rhoS_1 : checkRhoSmall ofTableData rhoTableData 1 = true := by decide +kernel

lemma cert_rhoS_2 : checkRhoSmall ofTableData rhoTableData 2 = true := by decide +kernel

lemma cert_rhoS_3 : checkRhoSmall ofTableData rhoTableData 3 = true := by decide +kernel

lemma cert_rhoS_4 : checkRhoSmall ofTableData rhoTableData 4 = true := by decide +kernel

lemma cert_rhoS_5 : checkRhoSmall ofTableData rhoTableData 5 = true := by decide +kernel

lemma cert_rhoS_6 : checkRhoSmall ofTableData rhoTableData 6 = true := by decide +kernel

noncomputable def rhoSCert7Right :=
  ofView7.map fun nd => rhoLoOfDual 7 nd.v0 nd.v1

noncomputable def rhoSCert7 : Nat → Bool := View.same (rhoView7) rhoSCert7Right

lemma rhoSCert7_0 : View.all rhoSCert7 0 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert7_1 : View.all rhoSCert7 320 109 := by
  unfold View.all
  decide +kernel

lemma rhoSCert7All : View.all rhoSCert7 0 429 :=
  (@View.merge rhoSCert7 0 320 109
      rhoSCert7_0
      rhoSCert7_1)

lemma cert_rhoS_7 : checkRhoSmall ofTableData rhoTableData 7 = true := by
  have h := rhoSCert7All
  unfold rhoSCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [rhoSCert7Right, View.map_data, ofRow7, rhoRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def rhoSCert8Right :=
  ofView8.map fun nd => rhoLoOfDual 8 nd.v0 nd.v1

noncomputable def rhoSCert8 : Nat → Bool := View.same (rhoView8) rhoSCert8Right

lemma rhoSCert8_0 : View.all rhoSCert8 0 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert8_1 : View.all rhoSCert8 320 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert8_2 : View.all rhoSCert8 640 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert8_3 : View.all rhoSCert8 960 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert8_4 : View.all rhoSCert8 1280 150 := by
  unfold View.all
  decide +kernel

lemma rhoSCert8All : View.all rhoSCert8 0 1430 :=
  (@View.merge rhoSCert8 0 640 790
      (@View.merge rhoSCert8 0 320 320
        rhoSCert8_0
        rhoSCert8_1)
      (@View.merge rhoSCert8 640 320 470
        rhoSCert8_2
        (@View.merge rhoSCert8 960 320 150
          rhoSCert8_3
          rhoSCert8_4)))

lemma cert_rhoS_8 : checkRhoSmall ofTableData rhoTableData 8 = true := by
  have h := rhoSCert8All
  unfold rhoSCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [rhoSCert8Right, View.map_data, ofRow8, rhoRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def rhoSCert9Right :=
  ofView9.map fun nd => rhoLoOfDual 9 nd.v0 nd.v1

noncomputable def rhoSCert9 : Nat → Bool := View.same (rhoView9) rhoSCert9Right

lemma rhoSCert9_0 : View.all rhoSCert9 0 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_1 : View.all rhoSCert9 320 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_2 : View.all rhoSCert9 640 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_3 : View.all rhoSCert9 960 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_4 : View.all rhoSCert9 1280 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_5 : View.all rhoSCert9 1600 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_6 : View.all rhoSCert9 1920 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_7 : View.all rhoSCert9 2240 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_8 : View.all rhoSCert9 2560 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_9 : View.all rhoSCert9 2880 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_10 : View.all rhoSCert9 3200 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_11 : View.all rhoSCert9 3520 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_12 : View.all rhoSCert9 3840 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_13 : View.all rhoSCert9 4160 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_14 : View.all rhoSCert9 4480 320 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9_15 : View.all rhoSCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma rhoSCert9All : View.all rhoSCert9 0 4862 :=
  (@View.merge rhoSCert9 0 2560 2302
      (@View.merge rhoSCert9 0 1280 1280
        (@View.merge rhoSCert9 0 640 640
          (@View.merge rhoSCert9 0 320 320
            rhoSCert9_0
            rhoSCert9_1)
          (@View.merge rhoSCert9 640 320 320
            rhoSCert9_2
            rhoSCert9_3))
        (@View.merge rhoSCert9 1280 640 640
          (@View.merge rhoSCert9 1280 320 320
            rhoSCert9_4
            rhoSCert9_5)
          (@View.merge rhoSCert9 1920 320 320
            rhoSCert9_6
            rhoSCert9_7)))
      (@View.merge rhoSCert9 2560 1280 1022
        (@View.merge rhoSCert9 2560 640 640
          (@View.merge rhoSCert9 2560 320 320
            rhoSCert9_8
            rhoSCert9_9)
          (@View.merge rhoSCert9 3200 320 320
            rhoSCert9_10
            rhoSCert9_11))
        (@View.merge rhoSCert9 3840 640 382
          (@View.merge rhoSCert9 3840 320 320
            rhoSCert9_12
            rhoSCert9_13)
          (@View.merge rhoSCert9 4480 320 62
            rhoSCert9_14
            rhoSCert9_15))))

lemma cert_rhoS_9 : checkRhoSmall ofTableData rhoTableData 9 = true := by
  have h := rhoSCert9All
  unfold rhoSCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [rhoSCert9Right, View.map_data, ofRow9, rhoRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
