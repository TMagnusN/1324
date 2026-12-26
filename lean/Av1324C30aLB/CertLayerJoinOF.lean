module

public import Av1324C30aLB.ForestViewsDual

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_ofS_1 : checkDualStep ofTableData ofRTableData wcTableData 1 = true := by decide +kernel

lemma cert_ofS_2 : checkDualStep ofTableData ofRTableData wcTableData 2 = true := by decide +kernel

lemma cert_ofS_3 : checkDualStep ofTableData ofRTableData wcTableData 3 = true := by decide +kernel

lemma cert_ofS_4 : checkDualStep ofTableData ofRTableData wcTableData 4 = true := by decide +kernel

lemma cert_ofS_5 : checkDualStep ofTableData ofRTableData wcTableData 5 = true := by decide +kernel

lemma cert_ofS_6 : checkDualStep ofTableData ofRTableData wcTableData 6 = true := by decide +kernel

noncomputable def ofSCert7Right :=
  View.products 7 ofRViews wcViews fun l c => mulDualNode l c 3

noncomputable def ofSCert7 : Nat → Bool := View.same (ofView7) ofSCert7Right

lemma ofSCert7_0 : View.all ofSCert7 0 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert7_1 : View.all ofSCert7 128 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert7_2 : View.all ofSCert7 256 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert7_3 : View.all ofSCert7 384 45 := by
  unfold View.all
  decide +kernel

lemma ofSCert7All : View.all ofSCert7 0 429 :=
  (@View.merge ofSCert7 0 256 173
      (@View.merge ofSCert7 0 128 128
        ofSCert7_0
        ofSCert7_1)
      (@View.merge ofSCert7 256 128 45
        ofSCert7_2
        ofSCert7_3))

lemma cert_ofS_7 : checkDualStep ofTableData ofRTableData wcTableData 7 = true := by
  have h := ofSCert7All
  unfold ofSCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [ofSCert7Right, View.products_eq, ofRData, wcData, ofRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def ofSCert8Right :=
  View.products 8 ofRViews wcViews fun l c => mulDualNode l c 2

noncomputable def ofSCert8 : Nat → Bool := View.same (ofView8) ofSCert8Right

lemma ofSCert8_0 : View.all ofSCert8 0 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_1 : View.all ofSCert8 128 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_2 : View.all ofSCert8 256 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_3 : View.all ofSCert8 384 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_4 : View.all ofSCert8 512 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_5 : View.all ofSCert8 640 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_6 : View.all ofSCert8 768 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_7 : View.all ofSCert8 896 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_8 : View.all ofSCert8 1024 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_9 : View.all ofSCert8 1152 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_10 : View.all ofSCert8 1280 128 := by
  unfold View.all
  decide +kernel

lemma ofSCert8_11 : View.all ofSCert8 1408 22 := by
  unfold View.all
  decide +kernel

lemma ofSCert8All : View.all ofSCert8 0 1430 :=
  (@View.merge ofSCert8 0 768 662
      (@View.merge ofSCert8 0 384 384
        (@View.merge ofSCert8 0 128 256
          ofSCert8_0
          (@View.merge ofSCert8 128 128 128
            ofSCert8_1
            ofSCert8_2))
        (@View.merge ofSCert8 384 128 256
          ofSCert8_3
          (@View.merge ofSCert8 512 128 128
            ofSCert8_4
            ofSCert8_5)))
      (@View.merge ofSCert8 768 384 278
        (@View.merge ofSCert8 768 128 256
          ofSCert8_6
          (@View.merge ofSCert8 896 128 128
            ofSCert8_7
            ofSCert8_8))
        (@View.merge ofSCert8 1152 128 150
          ofSCert8_9
          (@View.merge ofSCert8 1280 128 22
            ofSCert8_10
            ofSCert8_11))))

lemma cert_ofS_8 : checkDualStep ofTableData ofRTableData wcTableData 8 = true := by
  have h := ofSCert8All
  unfold ofSCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [ofSCert8Right, View.products_eq, ofRData, wcData, ofRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def ofSCert9Right :=
  View.products 9 ofRViews wcViews fun l c => mulDualNode l c 1

noncomputable def ofSCert9 : Nat → Bool := View.same (ofView9) ofSCert9Right

lemma ofSCert9_0 : View.all ofSCert9 0 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_1 : View.all ofSCert9 192 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_2 : View.all ofSCert9 384 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_3 : View.all ofSCert9 576 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_4 : View.all ofSCert9 768 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_5 : View.all ofSCert9 960 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_6 : View.all ofSCert9 1152 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_7 : View.all ofSCert9 1344 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_8 : View.all ofSCert9 1536 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_9 : View.all ofSCert9 1728 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_10 : View.all ofSCert9 1920 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_11 : View.all ofSCert9 2112 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_12 : View.all ofSCert9 2304 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_13 : View.all ofSCert9 2496 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_14 : View.all ofSCert9 2688 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_15 : View.all ofSCert9 2880 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_16 : View.all ofSCert9 3072 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_17 : View.all ofSCert9 3264 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_18 : View.all ofSCert9 3456 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_19 : View.all ofSCert9 3648 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_20 : View.all ofSCert9 3840 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_21 : View.all ofSCert9 4032 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_22 : View.all ofSCert9 4224 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_23 : View.all ofSCert9 4416 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_24 : View.all ofSCert9 4608 192 := by
  unfold View.all
  decide +kernel

lemma ofSCert9_25 : View.all ofSCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma ofSCert9All : View.all ofSCert9 0 4862 :=
  (@View.merge ofSCert9 0 2496 2366
      (@View.merge ofSCert9 0 1152 1344
        (@View.merge ofSCert9 0 576 576
          (@View.merge ofSCert9 0 192 384
            ofSCert9_0
            (@View.merge ofSCert9 192 192 192
              ofSCert9_1
              ofSCert9_2))
          (@View.merge ofSCert9 576 192 384
            ofSCert9_3
            (@View.merge ofSCert9 768 192 192
              ofSCert9_4
              ofSCert9_5)))
        (@View.merge ofSCert9 1152 576 768
          (@View.merge ofSCert9 1152 192 384
            ofSCert9_6
            (@View.merge ofSCert9 1344 192 192
              ofSCert9_7
              ofSCert9_8))
          (@View.merge ofSCert9 1728 384 384
            (@View.merge ofSCert9 1728 192 192
              ofSCert9_9
              ofSCert9_10)
            (@View.merge ofSCert9 2112 192 192
              ofSCert9_11
              ofSCert9_12))))
      (@View.merge ofSCert9 2496 1152 1214
        (@View.merge ofSCert9 2496 576 576
          (@View.merge ofSCert9 2496 192 384
            ofSCert9_13
            (@View.merge ofSCert9 2688 192 192
              ofSCert9_14
              ofSCert9_15))
          (@View.merge ofSCert9 3072 192 384
            ofSCert9_16
            (@View.merge ofSCert9 3264 192 192
              ofSCert9_17
              ofSCert9_18)))
        (@View.merge ofSCert9 3648 576 638
          (@View.merge ofSCert9 3648 192 384
            ofSCert9_19
            (@View.merge ofSCert9 3840 192 192
              ofSCert9_20
              ofSCert9_21))
          (@View.merge ofSCert9 4224 384 254
            (@View.merge ofSCert9 4224 192 192
              ofSCert9_22
              ofSCert9_23)
            (@View.merge ofSCert9 4608 192 62
              ofSCert9_24
              ofSCert9_25)))))

lemma cert_ofS_9 : checkDualStep ofTableData ofRTableData wcTableData 9 = true := by
  have h := ofSCert9All
  unfold ofSCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [ofSCert9Right, View.products_eq, ofRData, wcData, ofRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
