module

public import Av1324C30aLB.ForestViewsWL
public import Av1324C30aLB.ForestViewsY
public import Av1324C30aLB.TopLayer

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_products : topProducts 10000000000 YsmallData YRsmallData = true := by decide +kernel

noncomputable def topYCert10Right :=
  View.products 10 rlViews wlViews topEntry

noncomputable def topYCert10 : Nat → Bool := View.same (y0View10.map some) topYCert10Right

lemma topYCert10_0 : View.all topYCert10 0 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_1 : View.all topYCert10 384 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_2 : View.all topYCert10 768 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_3 : View.all topYCert10 1152 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_4 : View.all topYCert10 1536 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_5 : View.all topYCert10 1920 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_6 : View.all topYCert10 2304 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_7 : View.all topYCert10 2688 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_8 : View.all topYCert10 3072 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_9 : View.all topYCert10 3456 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_10 : View.all topYCert10 3840 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_11 : View.all topYCert10 4224 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_12 : View.all topYCert10 4608 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_13 : View.all topYCert10 4992 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_14 : View.all topYCert10 5376 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_15 : View.all topYCert10 5760 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_16 : View.all topYCert10 6144 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_17 : View.all topYCert10 6528 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_18 : View.all topYCert10 6912 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_19 : View.all topYCert10 7296 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_20 : View.all topYCert10 7680 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_21 : View.all topYCert10 8064 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_22 : View.all topYCert10 8448 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_23 : View.all topYCert10 8832 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_24 : View.all topYCert10 9216 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_25 : View.all topYCert10 9600 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_26 : View.all topYCert10 9984 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_27 : View.all topYCert10 10368 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_28 : View.all topYCert10 10752 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_29 : View.all topYCert10 11136 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_30 : View.all topYCert10 11520 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_31 : View.all topYCert10 11904 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_32 : View.all topYCert10 12288 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_33 : View.all topYCert10 12672 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_34 : View.all topYCert10 13056 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_35 : View.all topYCert10 13440 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_36 : View.all topYCert10 13824 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_37 : View.all topYCert10 14208 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_38 : View.all topYCert10 14592 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_39 : View.all topYCert10 14976 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_40 : View.all topYCert10 15360 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_41 : View.all topYCert10 15744 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_42 : View.all topYCert10 16128 384 := by
  unfold View.all
  decide +kernel

lemma topYCert10_43 : View.all topYCert10 16512 284 := by
  unfold View.all
  decide +kernel

lemma topYCert10All : View.all topYCert10 0 16796 :=
  (@View.merge topYCert10 0 8448 8348
      (@View.merge topYCert10 0 4224 4224
        (@View.merge topYCert10 0 1920 2304
          (@View.merge topYCert10 0 768 1152
            (@View.merge topYCert10 0 384 384
              topYCert10_0
              topYCert10_1)
            (@View.merge topYCert10 768 384 768
              topYCert10_2
              (@View.merge topYCert10 1152 384 384
                topYCert10_3
                topYCert10_4)))
          (@View.merge topYCert10 1920 1152 1152
            (@View.merge topYCert10 1920 384 768
              topYCert10_5
              (@View.merge topYCert10 2304 384 384
                topYCert10_6
                topYCert10_7))
            (@View.merge topYCert10 3072 384 768
              topYCert10_8
              (@View.merge topYCert10 3456 384 384
                topYCert10_9
                topYCert10_10))))
        (@View.merge topYCert10 4224 1920 2304
          (@View.merge topYCert10 4224 768 1152
            (@View.merge topYCert10 4224 384 384
              topYCert10_11
              topYCert10_12)
            (@View.merge topYCert10 4992 384 768
              topYCert10_13
              (@View.merge topYCert10 5376 384 384
                topYCert10_14
                topYCert10_15)))
          (@View.merge topYCert10 6144 1152 1152
            (@View.merge topYCert10 6144 384 768
              topYCert10_16
              (@View.merge topYCert10 6528 384 384
                topYCert10_17
                topYCert10_18))
            (@View.merge topYCert10 7296 384 768
              topYCert10_19
              (@View.merge topYCert10 7680 384 384
                topYCert10_20
                topYCert10_21)))))
      (@View.merge topYCert10 8448 4224 4124
        (@View.merge topYCert10 8448 1920 2304
          (@View.merge topYCert10 8448 768 1152
            (@View.merge topYCert10 8448 384 384
              topYCert10_22
              topYCert10_23)
            (@View.merge topYCert10 9216 384 768
              topYCert10_24
              (@View.merge topYCert10 9600 384 384
                topYCert10_25
                topYCert10_26)))
          (@View.merge topYCert10 10368 1152 1152
            (@View.merge topYCert10 10368 384 768
              topYCert10_27
              (@View.merge topYCert10 10752 384 384
                topYCert10_28
                topYCert10_29))
            (@View.merge topYCert10 11520 384 768
              topYCert10_30
              (@View.merge topYCert10 11904 384 384
                topYCert10_31
                topYCert10_32))))
        (@View.merge topYCert10 12672 1920 2204
          (@View.merge topYCert10 12672 768 1152
            (@View.merge topYCert10 12672 384 384
              topYCert10_33
              topYCert10_34)
            (@View.merge topYCert10 13440 384 768
              topYCert10_35
              (@View.merge topYCert10 13824 384 384
                topYCert10_36
                topYCert10_37)))
          (@View.merge topYCert10 14592 1152 1052
            (@View.merge topYCert10 14592 384 768
              topYCert10_38
              (@View.merge topYCert10 14976 384 384
                topYCert10_39
                topYCert10_40))
            (@View.merge topYCert10 15744 384 668
              topYCert10_41
              (@View.merge topYCert10 16128 384 284
                topYCert10_42
                topYCert10_43))))))

lemma cert_wl_last : (y0TableData.getD 10 []).map some = topEntries wlTableData rlTableData := by
  have h := topYCert10All
  unfold topYCert10 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [topYCert10Right, View.products_eq, rlData, wlData, View.map_data, y0Row10] at he
  exact he

end Av1324C30aLB
