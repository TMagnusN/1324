module

public import Av1324C30aLB.ForestViewsDual

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_wcS_1 : checkDualStep wcTableData wcRTableData wcTableData 1 = true := by decide +kernel

lemma cert_wcS_2 : checkDualStep wcTableData wcRTableData wcTableData 2 = true := by decide +kernel

lemma cert_wcS_3 : checkDualStep wcTableData wcRTableData wcTableData 3 = true := by decide +kernel

lemma cert_wcS_4 : checkDualStep wcTableData wcRTableData wcTableData 4 = true := by decide +kernel

lemma cert_wcS_5 : checkDualStep wcTableData wcRTableData wcTableData 5 = true := by decide +kernel

lemma cert_wcS_6 : checkDualStep wcTableData wcRTableData wcTableData 6 = true := by decide +kernel

noncomputable def wcSCert7Right :=
  View.products 7 wcRViews wcViews fun l c => mulDualNode l c 3

noncomputable def wcSCert7 : Nat → Bool := View.same (wcView7) wcSCert7Right

lemma wcSCert7_0 : View.all wcSCert7 0 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert7_1 : View.all wcSCert7 128 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert7_2 : View.all wcSCert7 256 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert7_3 : View.all wcSCert7 384 45 := by
  unfold View.all
  decide +kernel

lemma wcSCert7All : View.all wcSCert7 0 429 :=
  (@View.merge wcSCert7 0 256 173
      (@View.merge wcSCert7 0 128 128
        wcSCert7_0
        wcSCert7_1)
      (@View.merge wcSCert7 256 128 45
        wcSCert7_2
        wcSCert7_3))

lemma cert_wcS_7 : checkDualStep wcTableData wcRTableData wcTableData 7 = true := by
  have h := wcSCert7All
  unfold wcSCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wcSCert7Right, View.products_eq, wcRData, wcData, wcRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def wcSCert8Right :=
  View.products 8 wcRViews wcViews fun l c => mulDualNode l c 2

noncomputable def wcSCert8 : Nat → Bool := View.same (wcView8) wcSCert8Right

lemma wcSCert8_0 : View.all wcSCert8 0 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_1 : View.all wcSCert8 128 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_2 : View.all wcSCert8 256 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_3 : View.all wcSCert8 384 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_4 : View.all wcSCert8 512 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_5 : View.all wcSCert8 640 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_6 : View.all wcSCert8 768 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_7 : View.all wcSCert8 896 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_8 : View.all wcSCert8 1024 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_9 : View.all wcSCert8 1152 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_10 : View.all wcSCert8 1280 128 := by
  unfold View.all
  decide +kernel

lemma wcSCert8_11 : View.all wcSCert8 1408 22 := by
  unfold View.all
  decide +kernel

lemma wcSCert8All : View.all wcSCert8 0 1430 :=
  (@View.merge wcSCert8 0 768 662
      (@View.merge wcSCert8 0 384 384
        (@View.merge wcSCert8 0 128 256
          wcSCert8_0
          (@View.merge wcSCert8 128 128 128
            wcSCert8_1
            wcSCert8_2))
        (@View.merge wcSCert8 384 128 256
          wcSCert8_3
          (@View.merge wcSCert8 512 128 128
            wcSCert8_4
            wcSCert8_5)))
      (@View.merge wcSCert8 768 384 278
        (@View.merge wcSCert8 768 128 256
          wcSCert8_6
          (@View.merge wcSCert8 896 128 128
            wcSCert8_7
            wcSCert8_8))
        (@View.merge wcSCert8 1152 128 150
          wcSCert8_9
          (@View.merge wcSCert8 1280 128 22
            wcSCert8_10
            wcSCert8_11))))

lemma cert_wcS_8 : checkDualStep wcTableData wcRTableData wcTableData 8 = true := by
  have h := wcSCert8All
  unfold wcSCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wcSCert8Right, View.products_eq, wcRData, wcData, wcRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def wcSCert9Right :=
  View.products 9 wcRViews wcViews fun l c => mulDualNode l c 1

noncomputable def wcSCert9 : Nat → Bool := View.same (wcView9) wcSCert9Right

lemma wcSCert9_0 : View.all wcSCert9 0 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_1 : View.all wcSCert9 192 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_2 : View.all wcSCert9 384 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_3 : View.all wcSCert9 576 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_4 : View.all wcSCert9 768 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_5 : View.all wcSCert9 960 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_6 : View.all wcSCert9 1152 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_7 : View.all wcSCert9 1344 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_8 : View.all wcSCert9 1536 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_9 : View.all wcSCert9 1728 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_10 : View.all wcSCert9 1920 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_11 : View.all wcSCert9 2112 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_12 : View.all wcSCert9 2304 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_13 : View.all wcSCert9 2496 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_14 : View.all wcSCert9 2688 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_15 : View.all wcSCert9 2880 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_16 : View.all wcSCert9 3072 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_17 : View.all wcSCert9 3264 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_18 : View.all wcSCert9 3456 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_19 : View.all wcSCert9 3648 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_20 : View.all wcSCert9 3840 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_21 : View.all wcSCert9 4032 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_22 : View.all wcSCert9 4224 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_23 : View.all wcSCert9 4416 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_24 : View.all wcSCert9 4608 192 := by
  unfold View.all
  decide +kernel

lemma wcSCert9_25 : View.all wcSCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma wcSCert9All : View.all wcSCert9 0 4862 :=
  (@View.merge wcSCert9 0 2496 2366
      (@View.merge wcSCert9 0 1152 1344
        (@View.merge wcSCert9 0 576 576
          (@View.merge wcSCert9 0 192 384
            wcSCert9_0
            (@View.merge wcSCert9 192 192 192
              wcSCert9_1
              wcSCert9_2))
          (@View.merge wcSCert9 576 192 384
            wcSCert9_3
            (@View.merge wcSCert9 768 192 192
              wcSCert9_4
              wcSCert9_5)))
        (@View.merge wcSCert9 1152 576 768
          (@View.merge wcSCert9 1152 192 384
            wcSCert9_6
            (@View.merge wcSCert9 1344 192 192
              wcSCert9_7
              wcSCert9_8))
          (@View.merge wcSCert9 1728 384 384
            (@View.merge wcSCert9 1728 192 192
              wcSCert9_9
              wcSCert9_10)
            (@View.merge wcSCert9 2112 192 192
              wcSCert9_11
              wcSCert9_12))))
      (@View.merge wcSCert9 2496 1152 1214
        (@View.merge wcSCert9 2496 576 576
          (@View.merge wcSCert9 2496 192 384
            wcSCert9_13
            (@View.merge wcSCert9 2688 192 192
              wcSCert9_14
              wcSCert9_15))
          (@View.merge wcSCert9 3072 192 384
            wcSCert9_16
            (@View.merge wcSCert9 3264 192 192
              wcSCert9_17
              wcSCert9_18)))
        (@View.merge wcSCert9 3648 576 638
          (@View.merge wcSCert9 3648 192 384
            wcSCert9_19
            (@View.merge wcSCert9 3840 192 192
              wcSCert9_20
              wcSCert9_21))
          (@View.merge wcSCert9 4224 384 254
            (@View.merge wcSCert9 4224 192 192
              wcSCert9_22
              wcSCert9_23)
            (@View.merge wcSCert9 4608 192 62
              wcSCert9_24
              wcSCert9_25)))))

lemma cert_wcS_9 : checkDualStep wcTableData wcRTableData wcTableData 9 = true := by
  have h := wcSCert9All
  unfold wcSCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wcSCert9Right, View.products_eq, wcRData, wcData, wcRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
