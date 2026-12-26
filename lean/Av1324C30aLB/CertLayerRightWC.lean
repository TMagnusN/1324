module

public import Av1324C30aLB.ForestViewsDual

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_wcR_0 : checkDualRStep dualParamsVal wcTableData wcRTableData 0 = true := by decide +kernel

lemma cert_wcR_1 : checkDualRStep dualParamsVal wcTableData wcRTableData 1 = true := by decide +kernel

lemma cert_wcR_2 : checkDualRStep dualParamsVal wcTableData wcRTableData 2 = true := by decide +kernel

lemma cert_wcR_3 : checkDualRStep dualParamsVal wcTableData wcRTableData 3 = true := by decide +kernel

lemma cert_wcR_4 : checkDualRStep dualParamsVal wcTableData wcRTableData 4 = true := by decide +kernel

lemma cert_wcR_5 : checkDualRStep dualParamsVal wcTableData wcRTableData 5 = true := by decide +kernel

lemma cert_wcR_6 : checkDualRStep dualParamsVal wcTableData wcRTableData 6 = true := by decide +kernel

noncomputable def wcRCert7Right :=
  wcView7.map fun nd => applyRDual dualParamsVal nd 2

noncomputable def wcRCert7 : Nat → Bool := View.same (wcRView7) wcRCert7Right

lemma wcRCert7_0 : View.all wcRCert7 0 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert7_1 : View.all wcRCert7 128 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert7_2 : View.all wcRCert7 256 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert7_3 : View.all wcRCert7 384 45 := by
  unfold View.all
  decide +kernel

lemma wcRCert7All : View.all wcRCert7 0 429 :=
  (@View.merge wcRCert7 0 256 173
      (@View.merge wcRCert7 0 128 128
        wcRCert7_0
        wcRCert7_1)
      (@View.merge wcRCert7 256 128 45
        wcRCert7_2
        wcRCert7_3))

lemma cert_wcR_7 : checkDualRStep dualParamsVal wcTableData wcRTableData 7 = true := by
  have h := wcRCert7All
  unfold wcRCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wcRCert7Right, View.map_data, wcRow7, wcRRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def wcRCert8Right :=
  wcView8.map fun nd => applyRDual dualParamsVal nd 1

noncomputable def wcRCert8 : Nat → Bool := View.same (wcRView8) wcRCert8Right

lemma wcRCert8_0 : View.all wcRCert8 0 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_1 : View.all wcRCert8 128 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_2 : View.all wcRCert8 256 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_3 : View.all wcRCert8 384 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_4 : View.all wcRCert8 512 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_5 : View.all wcRCert8 640 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_6 : View.all wcRCert8 768 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_7 : View.all wcRCert8 896 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_8 : View.all wcRCert8 1024 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_9 : View.all wcRCert8 1152 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_10 : View.all wcRCert8 1280 128 := by
  unfold View.all
  decide +kernel

lemma wcRCert8_11 : View.all wcRCert8 1408 22 := by
  unfold View.all
  decide +kernel

lemma wcRCert8All : View.all wcRCert8 0 1430 :=
  (@View.merge wcRCert8 0 768 662
      (@View.merge wcRCert8 0 384 384
        (@View.merge wcRCert8 0 128 256
          wcRCert8_0
          (@View.merge wcRCert8 128 128 128
            wcRCert8_1
            wcRCert8_2))
        (@View.merge wcRCert8 384 128 256
          wcRCert8_3
          (@View.merge wcRCert8 512 128 128
            wcRCert8_4
            wcRCert8_5)))
      (@View.merge wcRCert8 768 384 278
        (@View.merge wcRCert8 768 128 256
          wcRCert8_6
          (@View.merge wcRCert8 896 128 128
            wcRCert8_7
            wcRCert8_8))
        (@View.merge wcRCert8 1152 128 150
          wcRCert8_9
          (@View.merge wcRCert8 1280 128 22
            wcRCert8_10
            wcRCert8_11))))

lemma cert_wcR_8 : checkDualRStep dualParamsVal wcTableData wcRTableData 8 = true := by
  have h := wcRCert8All
  unfold wcRCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wcRCert8Right, View.map_data, wcRow8, wcRRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def wcRCert9Right :=
  wcView9.map fun nd => applyRDual dualParamsVal nd 0

noncomputable def wcRCert9 : Nat → Bool := View.same (wcRView9) wcRCert9Right

lemma wcRCert9_0 : View.all wcRCert9 0 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_1 : View.all wcRCert9 160 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_2 : View.all wcRCert9 320 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_3 : View.all wcRCert9 480 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_4 : View.all wcRCert9 640 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_5 : View.all wcRCert9 800 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_6 : View.all wcRCert9 960 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_7 : View.all wcRCert9 1120 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_8 : View.all wcRCert9 1280 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_9 : View.all wcRCert9 1440 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_10 : View.all wcRCert9 1600 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_11 : View.all wcRCert9 1760 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_12 : View.all wcRCert9 1920 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_13 : View.all wcRCert9 2080 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_14 : View.all wcRCert9 2240 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_15 : View.all wcRCert9 2400 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_16 : View.all wcRCert9 2560 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_17 : View.all wcRCert9 2720 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_18 : View.all wcRCert9 2880 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_19 : View.all wcRCert9 3040 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_20 : View.all wcRCert9 3200 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_21 : View.all wcRCert9 3360 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_22 : View.all wcRCert9 3520 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_23 : View.all wcRCert9 3680 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_24 : View.all wcRCert9 3840 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_25 : View.all wcRCert9 4000 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_26 : View.all wcRCert9 4160 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_27 : View.all wcRCert9 4320 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_28 : View.all wcRCert9 4480 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_29 : View.all wcRCert9 4640 160 := by
  unfold View.all
  decide +kernel

lemma wcRCert9_30 : View.all wcRCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma wcRCert9All : View.all wcRCert9 0 4862 :=
  (@View.merge wcRCert9 0 2400 2462
      (@View.merge wcRCert9 0 1120 1280
        (@View.merge wcRCert9 0 480 640
          (@View.merge wcRCert9 0 160 320
            wcRCert9_0
            (@View.merge wcRCert9 160 160 160
              wcRCert9_1
              wcRCert9_2))
          (@View.merge wcRCert9 480 320 320
            (@View.merge wcRCert9 480 160 160
              wcRCert9_3
              wcRCert9_4)
            (@View.merge wcRCert9 800 160 160
              wcRCert9_5
              wcRCert9_6)))
        (@View.merge wcRCert9 1120 640 640
          (@View.merge wcRCert9 1120 320 320
            (@View.merge wcRCert9 1120 160 160
              wcRCert9_7
              wcRCert9_8)
            (@View.merge wcRCert9 1440 160 160
              wcRCert9_9
              wcRCert9_10))
          (@View.merge wcRCert9 1760 320 320
            (@View.merge wcRCert9 1760 160 160
              wcRCert9_11
              wcRCert9_12)
            (@View.merge wcRCert9 2080 160 160
              wcRCert9_13
              wcRCert9_14))))
      (@View.merge wcRCert9 2400 1280 1182
        (@View.merge wcRCert9 2400 640 640
          (@View.merge wcRCert9 2400 320 320
            (@View.merge wcRCert9 2400 160 160
              wcRCert9_15
              wcRCert9_16)
            (@View.merge wcRCert9 2720 160 160
              wcRCert9_17
              wcRCert9_18))
          (@View.merge wcRCert9 3040 320 320
            (@View.merge wcRCert9 3040 160 160
              wcRCert9_19
              wcRCert9_20)
            (@View.merge wcRCert9 3360 160 160
              wcRCert9_21
              wcRCert9_22)))
        (@View.merge wcRCert9 3680 640 542
          (@View.merge wcRCert9 3680 320 320
            (@View.merge wcRCert9 3680 160 160
              wcRCert9_23
              wcRCert9_24)
            (@View.merge wcRCert9 4000 160 160
              wcRCert9_25
              wcRCert9_26))
          (@View.merge wcRCert9 4320 320 222
            (@View.merge wcRCert9 4320 160 160
              wcRCert9_27
              wcRCert9_28)
            (@View.merge wcRCert9 4640 160 62
              wcRCert9_29
              wcRCert9_30)))))

lemma cert_wcR_9 : checkDualRStep dualParamsVal wcTableData wcRTableData 9 = true := by
  have h := wcRCert9All
  unfold wcRCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wcRCert9Right, View.map_data, wcRow9, wcRRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
