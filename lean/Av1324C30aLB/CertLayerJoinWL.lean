module

public import Av1324C30aLB.ForestViewsWL

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_wl_1 : checkWLTableStep wlTableData rlTableData 1 = true := by decide +kernel

lemma cert_wl_2 : checkWLTableStep wlTableData rlTableData 2 = true := by decide +kernel

lemma cert_wl_3 : checkWLTableStep wlTableData rlTableData 3 = true := by decide +kernel

lemma cert_wl_4 : checkWLTableStep wlTableData rlTableData 4 = true := by decide +kernel

lemma cert_wl_5 : checkWLTableStep wlTableData rlTableData 5 = true := by decide +kernel

lemma cert_wl_6 : checkWLTableStep wlTableData rlTableData 6 = true := by decide +kernel

noncomputable def wlCert7Right :=
  View.products 7 rlViews wlViews fun l c => mulWLNode l c 3

noncomputable def wlCert7 : Nat → Bool := View.same (wlView7) wlCert7Right

lemma wlCert7_0 : View.all wlCert7 0 128 := by
  unfold View.all
  decide +kernel

lemma wlCert7_1 : View.all wlCert7 128 128 := by
  unfold View.all
  decide +kernel

lemma wlCert7_2 : View.all wlCert7 256 128 := by
  unfold View.all
  decide +kernel

lemma wlCert7_3 : View.all wlCert7 384 45 := by
  unfold View.all
  decide +kernel

lemma wlCert7All : View.all wlCert7 0 429 :=
  (@View.merge wlCert7 0 256 173
      (@View.merge wlCert7 0 128 128
        wlCert7_0
        wlCert7_1)
      (@View.merge wlCert7 256 128 45
        wlCert7_2
        wlCert7_3))

lemma cert_wl_7 : checkWLTableStep wlTableData rlTableData 7 = true := by
  have h := wlCert7All
  unfold wlCert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wlCert7Right, View.products_eq, rlData, wlData, wlRow7] at he
  exact beq_iff_eq.mpr he

noncomputable def wlCert8Right :=
  View.products 8 rlViews wlViews fun l c => mulWLNode l c 2

noncomputable def wlCert8 : Nat → Bool := View.same (wlView8) wlCert8Right

lemma wlCert8_0 : View.all wlCert8 0 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_1 : View.all wlCert8 128 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_2 : View.all wlCert8 256 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_3 : View.all wlCert8 384 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_4 : View.all wlCert8 512 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_5 : View.all wlCert8 640 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_6 : View.all wlCert8 768 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_7 : View.all wlCert8 896 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_8 : View.all wlCert8 1024 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_9 : View.all wlCert8 1152 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_10 : View.all wlCert8 1280 128 := by
  unfold View.all
  decide +kernel

lemma wlCert8_11 : View.all wlCert8 1408 22 := by
  unfold View.all
  decide +kernel

lemma wlCert8All : View.all wlCert8 0 1430 :=
  (@View.merge wlCert8 0 768 662
      (@View.merge wlCert8 0 384 384
        (@View.merge wlCert8 0 128 256
          wlCert8_0
          (@View.merge wlCert8 128 128 128
            wlCert8_1
            wlCert8_2))
        (@View.merge wlCert8 384 128 256
          wlCert8_3
          (@View.merge wlCert8 512 128 128
            wlCert8_4
            wlCert8_5)))
      (@View.merge wlCert8 768 384 278
        (@View.merge wlCert8 768 128 256
          wlCert8_6
          (@View.merge wlCert8 896 128 128
            wlCert8_7
            wlCert8_8))
        (@View.merge wlCert8 1152 128 150
          wlCert8_9
          (@View.merge wlCert8 1280 128 22
            wlCert8_10
            wlCert8_11))))

lemma cert_wl_8 : checkWLTableStep wlTableData rlTableData 8 = true := by
  have h := wlCert8All
  unfold wlCert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wlCert8Right, View.products_eq, rlData, wlData, wlRow8] at he
  exact beq_iff_eq.mpr he

noncomputable def wlCert9Right :=
  View.products 9 rlViews wlViews fun l c => mulWLNode l c 1

noncomputable def wlCert9 : Nat → Bool := View.same (wlView9) wlCert9Right

lemma wlCert9_0 : View.all wlCert9 0 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_1 : View.all wlCert9 192 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_2 : View.all wlCert9 384 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_3 : View.all wlCert9 576 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_4 : View.all wlCert9 768 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_5 : View.all wlCert9 960 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_6 : View.all wlCert9 1152 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_7 : View.all wlCert9 1344 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_8 : View.all wlCert9 1536 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_9 : View.all wlCert9 1728 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_10 : View.all wlCert9 1920 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_11 : View.all wlCert9 2112 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_12 : View.all wlCert9 2304 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_13 : View.all wlCert9 2496 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_14 : View.all wlCert9 2688 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_15 : View.all wlCert9 2880 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_16 : View.all wlCert9 3072 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_17 : View.all wlCert9 3264 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_18 : View.all wlCert9 3456 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_19 : View.all wlCert9 3648 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_20 : View.all wlCert9 3840 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_21 : View.all wlCert9 4032 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_22 : View.all wlCert9 4224 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_23 : View.all wlCert9 4416 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_24 : View.all wlCert9 4608 192 := by
  unfold View.all
  decide +kernel

lemma wlCert9_25 : View.all wlCert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma wlCert9All : View.all wlCert9 0 4862 :=
  (@View.merge wlCert9 0 2496 2366
      (@View.merge wlCert9 0 1152 1344
        (@View.merge wlCert9 0 576 576
          (@View.merge wlCert9 0 192 384
            wlCert9_0
            (@View.merge wlCert9 192 192 192
              wlCert9_1
              wlCert9_2))
          (@View.merge wlCert9 576 192 384
            wlCert9_3
            (@View.merge wlCert9 768 192 192
              wlCert9_4
              wlCert9_5)))
        (@View.merge wlCert9 1152 576 768
          (@View.merge wlCert9 1152 192 384
            wlCert9_6
            (@View.merge wlCert9 1344 192 192
              wlCert9_7
              wlCert9_8))
          (@View.merge wlCert9 1728 384 384
            (@View.merge wlCert9 1728 192 192
              wlCert9_9
              wlCert9_10)
            (@View.merge wlCert9 2112 192 192
              wlCert9_11
              wlCert9_12))))
      (@View.merge wlCert9 2496 1152 1214
        (@View.merge wlCert9 2496 576 576
          (@View.merge wlCert9 2496 192 384
            wlCert9_13
            (@View.merge wlCert9 2688 192 192
              wlCert9_14
              wlCert9_15))
          (@View.merge wlCert9 3072 192 384
            wlCert9_16
            (@View.merge wlCert9 3264 192 192
              wlCert9_17
              wlCert9_18)))
        (@View.merge wlCert9 3648 576 638
          (@View.merge wlCert9 3648 192 384
            wlCert9_19
            (@View.merge wlCert9 3840 192 192
              wlCert9_20
              wlCert9_21))
          (@View.merge wlCert9 4224 384 254
            (@View.merge wlCert9 4224 192 192
              wlCert9_22
              wlCert9_23)
            (@View.merge wlCert9 4608 192 62
              wlCert9_24
              wlCert9_25)))))

lemma cert_wl_9 : checkWLTableStep wlTableData rlTableData 9 = true := by
  have h := wlCert9All
  unfold wlCert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [wlCert9Right, View.products_eq, rlData, wlData, wlRow9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
