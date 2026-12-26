module

public import Av1324C30aLB.ForestViewsDual

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_ofR_0 : checkDualRStep dualParamsVal ofTableData ofRTableData 0 = true := by decide +kernel

lemma cert_ofR_1 : checkDualRStep dualParamsVal ofTableData ofRTableData 1 = true := by decide +kernel

lemma cert_ofR_2 : checkDualRStep dualParamsVal ofTableData ofRTableData 2 = true := by decide +kernel

lemma cert_ofR_3 : checkDualRStep dualParamsVal ofTableData ofRTableData 3 = true := by decide +kernel

lemma cert_ofR_4 : checkDualRStep dualParamsVal ofTableData ofRTableData 4 = true := by decide +kernel

lemma cert_ofR_5 : checkDualRStep dualParamsVal ofTableData ofRTableData 5 = true := by decide +kernel

lemma cert_ofR_6 : checkDualRStep dualParamsVal ofTableData ofRTableData 6 = true := by decide +kernel

noncomputable def ofRCert7Right :=
  ofView7.map fun nd => applyRDual dualParamsVal nd 2

noncomputable def ofRCert7 : Nat → Bool := View.same (ofRView7) ofRCert7Right

lemma ofRCert7_0 : View.all ofRCert7 0 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert7_1 : View.all ofRCert7 128 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert7_2 : View.all ofRCert7 256 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert7_3 : View.all ofRCert7 384 45 := by
  unfold View.all
  decide +kernel

lemma ofRCert7All : View.all ofRCert7 0 429 :=
  (@View.merge ofRCert7 0 256 173
      (@View.merge ofRCert7 0 128 128
        ofRCert7_0
        ofRCert7_1)
      (@View.merge ofRCert7 256 128 45
        ofRCert7_2
        ofRCert7_3))

lemma cert_ofR_7 : checkDualRStep dualParamsVal ofTableData ofRTableData 7 = true := by
  have h := ofRCert7All
  unfold ofRCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [ofRCert7Right, View.map_data, ofRow7, ofRRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def ofRCert8Right :=
  ofView8.map fun nd => applyRDual dualParamsVal nd 1

noncomputable def ofRCert8 : Nat → Bool := View.same (ofRView8) ofRCert8Right

lemma ofRCert8_0 : View.all ofRCert8 0 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_1 : View.all ofRCert8 128 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_2 : View.all ofRCert8 256 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_3 : View.all ofRCert8 384 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_4 : View.all ofRCert8 512 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_5 : View.all ofRCert8 640 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_6 : View.all ofRCert8 768 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_7 : View.all ofRCert8 896 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_8 : View.all ofRCert8 1024 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_9 : View.all ofRCert8 1152 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_10 : View.all ofRCert8 1280 128 := by
  unfold View.all
  decide +kernel

lemma ofRCert8_11 : View.all ofRCert8 1408 22 := by
  unfold View.all
  decide +kernel

lemma ofRCert8All : View.all ofRCert8 0 1430 :=
  (@View.merge ofRCert8 0 768 662
      (@View.merge ofRCert8 0 384 384
        (@View.merge ofRCert8 0 128 256
          ofRCert8_0
          (@View.merge ofRCert8 128 128 128
            ofRCert8_1
            ofRCert8_2))
        (@View.merge ofRCert8 384 128 256
          ofRCert8_3
          (@View.merge ofRCert8 512 128 128
            ofRCert8_4
            ofRCert8_5)))
      (@View.merge ofRCert8 768 384 278
        (@View.merge ofRCert8 768 128 256
          ofRCert8_6
          (@View.merge ofRCert8 896 128 128
            ofRCert8_7
            ofRCert8_8))
        (@View.merge ofRCert8 1152 128 150
          ofRCert8_9
          (@View.merge ofRCert8 1280 128 22
            ofRCert8_10
            ofRCert8_11))))

lemma cert_ofR_8 : checkDualRStep dualParamsVal ofTableData ofRTableData 8 = true := by
  have h := ofRCert8All
  unfold ofRCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [ofRCert8Right, View.map_data, ofRow8, ofRRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def ofRCert9Right :=
  ofView9.map fun nd => applyRDual dualParamsVal nd 0

noncomputable def ofRCert9 : Nat → Bool := View.same (ofRView9) ofRCert9Right

lemma ofRCert9_0 : View.all ofRCert9 0 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_1 : View.all ofRCert9 160 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_2 : View.all ofRCert9 320 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_3 : View.all ofRCert9 480 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_4 : View.all ofRCert9 640 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_5 : View.all ofRCert9 800 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_6 : View.all ofRCert9 960 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_7 : View.all ofRCert9 1120 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_8 : View.all ofRCert9 1280 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_9 : View.all ofRCert9 1440 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_10 : View.all ofRCert9 1600 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_11 : View.all ofRCert9 1760 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_12 : View.all ofRCert9 1920 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_13 : View.all ofRCert9 2080 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_14 : View.all ofRCert9 2240 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_15 : View.all ofRCert9 2400 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_16 : View.all ofRCert9 2560 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_17 : View.all ofRCert9 2720 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_18 : View.all ofRCert9 2880 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_19 : View.all ofRCert9 3040 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_20 : View.all ofRCert9 3200 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_21 : View.all ofRCert9 3360 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_22 : View.all ofRCert9 3520 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_23 : View.all ofRCert9 3680 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_24 : View.all ofRCert9 3840 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_25 : View.all ofRCert9 4000 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_26 : View.all ofRCert9 4160 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_27 : View.all ofRCert9 4320 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_28 : View.all ofRCert9 4480 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_29 : View.all ofRCert9 4640 160 := by
  unfold View.all
  decide +kernel

lemma ofRCert9_30 : View.all ofRCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma ofRCert9All : View.all ofRCert9 0 4862 :=
  (@View.merge ofRCert9 0 2400 2462
      (@View.merge ofRCert9 0 1120 1280
        (@View.merge ofRCert9 0 480 640
          (@View.merge ofRCert9 0 160 320
            ofRCert9_0
            (@View.merge ofRCert9 160 160 160
              ofRCert9_1
              ofRCert9_2))
          (@View.merge ofRCert9 480 320 320
            (@View.merge ofRCert9 480 160 160
              ofRCert9_3
              ofRCert9_4)
            (@View.merge ofRCert9 800 160 160
              ofRCert9_5
              ofRCert9_6)))
        (@View.merge ofRCert9 1120 640 640
          (@View.merge ofRCert9 1120 320 320
            (@View.merge ofRCert9 1120 160 160
              ofRCert9_7
              ofRCert9_8)
            (@View.merge ofRCert9 1440 160 160
              ofRCert9_9
              ofRCert9_10))
          (@View.merge ofRCert9 1760 320 320
            (@View.merge ofRCert9 1760 160 160
              ofRCert9_11
              ofRCert9_12)
            (@View.merge ofRCert9 2080 160 160
              ofRCert9_13
              ofRCert9_14))))
      (@View.merge ofRCert9 2400 1280 1182
        (@View.merge ofRCert9 2400 640 640
          (@View.merge ofRCert9 2400 320 320
            (@View.merge ofRCert9 2400 160 160
              ofRCert9_15
              ofRCert9_16)
            (@View.merge ofRCert9 2720 160 160
              ofRCert9_17
              ofRCert9_18))
          (@View.merge ofRCert9 3040 320 320
            (@View.merge ofRCert9 3040 160 160
              ofRCert9_19
              ofRCert9_20)
            (@View.merge ofRCert9 3360 160 160
              ofRCert9_21
              ofRCert9_22)))
        (@View.merge ofRCert9 3680 640 542
          (@View.merge ofRCert9 3680 320 320
            (@View.merge ofRCert9 3680 160 160
              ofRCert9_23
              ofRCert9_24)
            (@View.merge ofRCert9 4000 160 160
              ofRCert9_25
              ofRCert9_26))
          (@View.merge ofRCert9 4320 320 222
            (@View.merge ofRCert9 4320 160 160
              ofRCert9_27
              ofRCert9_28)
            (@View.merge ofRCert9 4640 160 62
              ofRCert9_29
              ofRCert9_30)))))

lemma cert_ofR_9 : checkDualRStep dualParamsVal ofTableData ofRTableData 9 = true := by
  have h := ofRCert9All
  unfold ofRCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [ofRCert9Right, View.map_data, ofRow9, ofRRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
