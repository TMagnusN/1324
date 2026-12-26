module

public import Av1324C30aLB.ForestViewsDual
public import Av1324C30aLB.ForestViewsRho

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

noncomputable def topRhoCert10Right :=
  View.products 10 ofRViews wcViews fun l c =>
    let gw := dMulIv (l.v0, l.v1) (c.v0, c.v1)
    rhoLoOfDual 10 gw.1 gw.2

noncomputable def topRhoCert10 : Nat → Bool := View.same (rhoView10) topRhoCert10Right

lemma topRhoCert10_0 : View.all topRhoCert10 0 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_1 : View.all topRhoCert10 256 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_2 : View.all topRhoCert10 512 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_3 : View.all topRhoCert10 768 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_4 : View.all topRhoCert10 1024 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_5 : View.all topRhoCert10 1280 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_6 : View.all topRhoCert10 1536 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_7 : View.all topRhoCert10 1792 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_8 : View.all topRhoCert10 2048 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_9 : View.all topRhoCert10 2304 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_10 : View.all topRhoCert10 2560 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_11 : View.all topRhoCert10 2816 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_12 : View.all topRhoCert10 3072 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_13 : View.all topRhoCert10 3328 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_14 : View.all topRhoCert10 3584 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_15 : View.all topRhoCert10 3840 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_16 : View.all topRhoCert10 4096 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_17 : View.all topRhoCert10 4352 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_18 : View.all topRhoCert10 4608 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_19 : View.all topRhoCert10 4864 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_20 : View.all topRhoCert10 5120 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_21 : View.all topRhoCert10 5376 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_22 : View.all topRhoCert10 5632 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_23 : View.all topRhoCert10 5888 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_24 : View.all topRhoCert10 6144 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_25 : View.all topRhoCert10 6400 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_26 : View.all topRhoCert10 6656 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_27 : View.all topRhoCert10 6912 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_28 : View.all topRhoCert10 7168 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_29 : View.all topRhoCert10 7424 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_30 : View.all topRhoCert10 7680 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_31 : View.all topRhoCert10 7936 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_32 : View.all topRhoCert10 8192 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_33 : View.all topRhoCert10 8448 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_34 : View.all topRhoCert10 8704 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_35 : View.all topRhoCert10 8960 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_36 : View.all topRhoCert10 9216 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_37 : View.all topRhoCert10 9472 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_38 : View.all topRhoCert10 9728 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_39 : View.all topRhoCert10 9984 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_40 : View.all topRhoCert10 10240 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_41 : View.all topRhoCert10 10496 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_42 : View.all topRhoCert10 10752 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_43 : View.all topRhoCert10 11008 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_44 : View.all topRhoCert10 11264 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_45 : View.all topRhoCert10 11520 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_46 : View.all topRhoCert10 11776 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_47 : View.all topRhoCert10 12032 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_48 : View.all topRhoCert10 12288 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_49 : View.all topRhoCert10 12544 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_50 : View.all topRhoCert10 12800 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_51 : View.all topRhoCert10 13056 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_52 : View.all topRhoCert10 13312 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_53 : View.all topRhoCert10 13568 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_54 : View.all topRhoCert10 13824 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_55 : View.all topRhoCert10 14080 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_56 : View.all topRhoCert10 14336 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_57 : View.all topRhoCert10 14592 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_58 : View.all topRhoCert10 14848 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_59 : View.all topRhoCert10 15104 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_60 : View.all topRhoCert10 15360 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_61 : View.all topRhoCert10 15616 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_62 : View.all topRhoCert10 15872 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_63 : View.all topRhoCert10 16128 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_64 : View.all topRhoCert10 16384 256 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10_65 : View.all topRhoCert10 16640 156 := by
  unfold View.all
  decide +kernel

lemma topRhoCert10All : View.all topRhoCert10 0 16796 :=
  (@View.merge topRhoCert10 0 8448 8348
      (@View.merge topRhoCert10 0 4096 4352
        (@View.merge topRhoCert10 0 2048 2048
          (@View.merge topRhoCert10 0 1024 1024
            (@View.merge topRhoCert10 0 512 512
              (@View.merge topRhoCert10 0 256 256
                topRhoCert10_0
                topRhoCert10_1)
              (@View.merge topRhoCert10 512 256 256
                topRhoCert10_2
                topRhoCert10_3))
            (@View.merge topRhoCert10 1024 512 512
              (@View.merge topRhoCert10 1024 256 256
                topRhoCert10_4
                topRhoCert10_5)
              (@View.merge topRhoCert10 1536 256 256
                topRhoCert10_6
                topRhoCert10_7)))
          (@View.merge topRhoCert10 2048 1024 1024
            (@View.merge topRhoCert10 2048 512 512
              (@View.merge topRhoCert10 2048 256 256
                topRhoCert10_8
                topRhoCert10_9)
              (@View.merge topRhoCert10 2560 256 256
                topRhoCert10_10
                topRhoCert10_11))
            (@View.merge topRhoCert10 3072 512 512
              (@View.merge topRhoCert10 3072 256 256
                topRhoCert10_12
                topRhoCert10_13)
              (@View.merge topRhoCert10 3584 256 256
                topRhoCert10_14
                topRhoCert10_15))))
        (@View.merge topRhoCert10 4096 2048 2304
          (@View.merge topRhoCert10 4096 1024 1024
            (@View.merge topRhoCert10 4096 512 512
              (@View.merge topRhoCert10 4096 256 256
                topRhoCert10_16
                topRhoCert10_17)
              (@View.merge topRhoCert10 4608 256 256
                topRhoCert10_18
                topRhoCert10_19))
            (@View.merge topRhoCert10 5120 512 512
              (@View.merge topRhoCert10 5120 256 256
                topRhoCert10_20
                topRhoCert10_21)
              (@View.merge topRhoCert10 5632 256 256
                topRhoCert10_22
                topRhoCert10_23)))
          (@View.merge topRhoCert10 6144 1024 1280
            (@View.merge topRhoCert10 6144 512 512
              (@View.merge topRhoCert10 6144 256 256
                topRhoCert10_24
                topRhoCert10_25)
              (@View.merge topRhoCert10 6656 256 256
                topRhoCert10_26
                topRhoCert10_27))
            (@View.merge topRhoCert10 7168 512 768
              (@View.merge topRhoCert10 7168 256 256
                topRhoCert10_28
                topRhoCert10_29)
              (@View.merge topRhoCert10 7680 256 512
                topRhoCert10_30
                (@View.merge topRhoCert10 7936 256 256
                  topRhoCert10_31
                  topRhoCert10_32))))))
      (@View.merge topRhoCert10 8448 4096 4252
        (@View.merge topRhoCert10 8448 2048 2048
          (@View.merge topRhoCert10 8448 1024 1024
            (@View.merge topRhoCert10 8448 512 512
              (@View.merge topRhoCert10 8448 256 256
                topRhoCert10_33
                topRhoCert10_34)
              (@View.merge topRhoCert10 8960 256 256
                topRhoCert10_35
                topRhoCert10_36))
            (@View.merge topRhoCert10 9472 512 512
              (@View.merge topRhoCert10 9472 256 256
                topRhoCert10_37
                topRhoCert10_38)
              (@View.merge topRhoCert10 9984 256 256
                topRhoCert10_39
                topRhoCert10_40)))
          (@View.merge topRhoCert10 10496 1024 1024
            (@View.merge topRhoCert10 10496 512 512
              (@View.merge topRhoCert10 10496 256 256
                topRhoCert10_41
                topRhoCert10_42)
              (@View.merge topRhoCert10 11008 256 256
                topRhoCert10_43
                topRhoCert10_44))
            (@View.merge topRhoCert10 11520 512 512
              (@View.merge topRhoCert10 11520 256 256
                topRhoCert10_45
                topRhoCert10_46)
              (@View.merge topRhoCert10 12032 256 256
                topRhoCert10_47
                topRhoCert10_48))))
        (@View.merge topRhoCert10 12544 2048 2204
          (@View.merge topRhoCert10 12544 1024 1024
            (@View.merge topRhoCert10 12544 512 512
              (@View.merge topRhoCert10 12544 256 256
                topRhoCert10_49
                topRhoCert10_50)
              (@View.merge topRhoCert10 13056 256 256
                topRhoCert10_51
                topRhoCert10_52))
            (@View.merge topRhoCert10 13568 512 512
              (@View.merge topRhoCert10 13568 256 256
                topRhoCert10_53
                topRhoCert10_54)
              (@View.merge topRhoCert10 14080 256 256
                topRhoCert10_55
                topRhoCert10_56)))
          (@View.merge topRhoCert10 14592 1024 1180
            (@View.merge topRhoCert10 14592 512 512
              (@View.merge topRhoCert10 14592 256 256
                topRhoCert10_57
                topRhoCert10_58)
              (@View.merge topRhoCert10 15104 256 256
                topRhoCert10_59
                topRhoCert10_60))
            (@View.merge topRhoCert10 15616 512 668
              (@View.merge topRhoCert10 15616 256 256
                topRhoCert10_61
                topRhoCert10_62)
              (@View.merge topRhoCert10 16128 256 412
                topRhoCert10_63
                (@View.merge topRhoCert10 16384 256 156
                  topRhoCert10_64
                  topRhoCert10_65)))))))

lemma cert_rho_last : checkRhoLast ofRTableData wcTableData (rhoTableData.getD 10 []) = true := by
  have h := topRhoCert10All
  unfold topRhoCert10 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [topRhoCert10Right, View.products_eq, ofRData, wcData, rhoRow10] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
