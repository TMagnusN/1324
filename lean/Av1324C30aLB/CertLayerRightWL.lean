module

public import Av1324C30aLB.ForestViewsWL

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_rl_0 : checkRLTableStep wlParamsVal wlTableData rlTableData 0 = true := by decide +kernel

lemma cert_rl_1 : checkRLTableStep wlParamsVal wlTableData rlTableData 1 = true := by decide +kernel

lemma cert_rl_2 : checkRLTableStep wlParamsVal wlTableData rlTableData 2 = true := by decide +kernel

lemma cert_rl_3 : checkRLTableStep wlParamsVal wlTableData rlTableData 3 = true := by decide +kernel

lemma cert_rl_4 : checkRLTableStep wlParamsVal wlTableData rlTableData 4 = true := by decide +kernel

lemma cert_rl_5 : checkRLTableStep wlParamsVal wlTableData rlTableData 5 = true := by decide +kernel

lemma cert_rl_6 : checkRLTableStep wlParamsVal wlTableData rlTableData 6 = true := by decide +kernel

noncomputable def rlCert7Right :=
  wlView7.map fun nd => applyRWL wlParamsVal nd 2

noncomputable def rlCert7 : Nat → Bool := View.same (rlView7) rlCert7Right

lemma rlCert7_0 : View.all rlCert7 0 128 := by
  unfold View.all
  decide +kernel

lemma rlCert7_1 : View.all rlCert7 128 128 := by
  unfold View.all
  decide +kernel

lemma rlCert7_2 : View.all rlCert7 256 128 := by
  unfold View.all
  decide +kernel

lemma rlCert7_3 : View.all rlCert7 384 45 := by
  unfold View.all
  decide +kernel

lemma rlCert7All : View.all rlCert7 0 429 :=
  (@View.merge rlCert7 0 256 173
      (@View.merge rlCert7 0 128 128
        rlCert7_0
        rlCert7_1)
      (@View.merge rlCert7 256 128 45
        rlCert7_2
        rlCert7_3))

lemma cert_rl_7 : checkRLTableStep wlParamsVal wlTableData rlTableData 7 = true := by
  have h := rlCert7All
  unfold rlCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [rlCert7Right, View.map_data, wlRow7, rlRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def rlCert8Right :=
  wlView8.map fun nd => applyRWL wlParamsVal nd 1

noncomputable def rlCert8 : Nat → Bool := View.same (rlView8) rlCert8Right

lemma rlCert8_0 : View.all rlCert8 0 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_1 : View.all rlCert8 128 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_2 : View.all rlCert8 256 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_3 : View.all rlCert8 384 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_4 : View.all rlCert8 512 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_5 : View.all rlCert8 640 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_6 : View.all rlCert8 768 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_7 : View.all rlCert8 896 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_8 : View.all rlCert8 1024 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_9 : View.all rlCert8 1152 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_10 : View.all rlCert8 1280 128 := by
  unfold View.all
  decide +kernel

lemma rlCert8_11 : View.all rlCert8 1408 22 := by
  unfold View.all
  decide +kernel

lemma rlCert8All : View.all rlCert8 0 1430 :=
  (@View.merge rlCert8 0 768 662
      (@View.merge rlCert8 0 384 384
        (@View.merge rlCert8 0 128 256
          rlCert8_0
          (@View.merge rlCert8 128 128 128
            rlCert8_1
            rlCert8_2))
        (@View.merge rlCert8 384 128 256
          rlCert8_3
          (@View.merge rlCert8 512 128 128
            rlCert8_4
            rlCert8_5)))
      (@View.merge rlCert8 768 384 278
        (@View.merge rlCert8 768 128 256
          rlCert8_6
          (@View.merge rlCert8 896 128 128
            rlCert8_7
            rlCert8_8))
        (@View.merge rlCert8 1152 128 150
          rlCert8_9
          (@View.merge rlCert8 1280 128 22
            rlCert8_10
            rlCert8_11))))

lemma cert_rl_8 : checkRLTableStep wlParamsVal wlTableData rlTableData 8 = true := by
  have h := rlCert8All
  unfold rlCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [rlCert8Right, View.map_data, wlRow8, rlRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def rlCert9Right :=
  wlView9.map fun nd => applyRWL wlParamsVal nd 0

noncomputable def rlCert9 : Nat → Bool := View.same (rlView9) rlCert9Right

lemma rlCert9_0 : View.all rlCert9 0 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_1 : View.all rlCert9 160 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_2 : View.all rlCert9 320 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_3 : View.all rlCert9 480 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_4 : View.all rlCert9 640 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_5 : View.all rlCert9 800 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_6 : View.all rlCert9 960 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_7 : View.all rlCert9 1120 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_8 : View.all rlCert9 1280 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_9 : View.all rlCert9 1440 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_10 : View.all rlCert9 1600 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_11 : View.all rlCert9 1760 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_12 : View.all rlCert9 1920 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_13 : View.all rlCert9 2080 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_14 : View.all rlCert9 2240 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_15 : View.all rlCert9 2400 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_16 : View.all rlCert9 2560 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_17 : View.all rlCert9 2720 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_18 : View.all rlCert9 2880 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_19 : View.all rlCert9 3040 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_20 : View.all rlCert9 3200 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_21 : View.all rlCert9 3360 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_22 : View.all rlCert9 3520 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_23 : View.all rlCert9 3680 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_24 : View.all rlCert9 3840 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_25 : View.all rlCert9 4000 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_26 : View.all rlCert9 4160 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_27 : View.all rlCert9 4320 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_28 : View.all rlCert9 4480 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_29 : View.all rlCert9 4640 160 := by
  unfold View.all
  decide +kernel

lemma rlCert9_30 : View.all rlCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma rlCert9All : View.all rlCert9 0 4862 :=
  (@View.merge rlCert9 0 2400 2462
      (@View.merge rlCert9 0 1120 1280
        (@View.merge rlCert9 0 480 640
          (@View.merge rlCert9 0 160 320
            rlCert9_0
            (@View.merge rlCert9 160 160 160
              rlCert9_1
              rlCert9_2))
          (@View.merge rlCert9 480 320 320
            (@View.merge rlCert9 480 160 160
              rlCert9_3
              rlCert9_4)
            (@View.merge rlCert9 800 160 160
              rlCert9_5
              rlCert9_6)))
        (@View.merge rlCert9 1120 640 640
          (@View.merge rlCert9 1120 320 320
            (@View.merge rlCert9 1120 160 160
              rlCert9_7
              rlCert9_8)
            (@View.merge rlCert9 1440 160 160
              rlCert9_9
              rlCert9_10))
          (@View.merge rlCert9 1760 320 320
            (@View.merge rlCert9 1760 160 160
              rlCert9_11
              rlCert9_12)
            (@View.merge rlCert9 2080 160 160
              rlCert9_13
              rlCert9_14))))
      (@View.merge rlCert9 2400 1280 1182
        (@View.merge rlCert9 2400 640 640
          (@View.merge rlCert9 2400 320 320
            (@View.merge rlCert9 2400 160 160
              rlCert9_15
              rlCert9_16)
            (@View.merge rlCert9 2720 160 160
              rlCert9_17
              rlCert9_18))
          (@View.merge rlCert9 3040 320 320
            (@View.merge rlCert9 3040 160 160
              rlCert9_19
              rlCert9_20)
            (@View.merge rlCert9 3360 160 160
              rlCert9_21
              rlCert9_22)))
        (@View.merge rlCert9 3680 640 542
          (@View.merge rlCert9 3680 320 320
            (@View.merge rlCert9 3680 160 160
              rlCert9_23
              rlCert9_24)
            (@View.merge rlCert9 4000 160 160
              rlCert9_25
              rlCert9_26))
          (@View.merge rlCert9 4320 320 222
            (@View.merge rlCert9 4320 160 160
              rlCert9_27
              rlCert9_28)
            (@View.merge rlCert9 4640 160 62
              rlCert9_29
              rlCert9_30)))))

lemma cert_rl_9 : checkRLTableStep wlParamsVal wlTableData rlTableData 9 = true := by
  have h := rlCert9All
  unfold rlCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [rlCert9Right, View.map_data, wlRow9, rlRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
