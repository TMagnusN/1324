module

public import Av1324C30aLB.KeyViews

@[expose] public section

namespace Av1324C30aLB.Keys

set_option Elab.async false

lemma row1 : keyR1 = generated key 0 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row2 : keyR2 = generated key 1 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row3 : keyR3 = generated key 2 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row4 : keyR4 = generated key 3 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row5 : keyR5 = generated key 4 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row6 : keyR6 = generated key 5 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row7 : keyR7 = generated key 6 := by
  apply beq_iff_eq.mp
  decide +kernel

lemma row8 : keyR8 = generated key 7 := by
  apply beq_iff_eq.mp
  decide +kernel

noncomputable def checkKeys9 := View.same kv9 (product tagLevels 8)

private lemma row9At0 : View.all checkKeys9 0 384 := by
  unfold View.all
  decide +kernel

private lemma row9At384 : View.all checkKeys9 384 384 := by
  unfold View.all
  decide +kernel

private lemma row9At768 : View.all checkKeys9 768 384 := by
  unfold View.all
  decide +kernel

private lemma row9At1152 : View.all checkKeys9 1152 384 := by
  unfold View.all
  decide +kernel

private lemma row9At1536 : View.all checkKeys9 1536 384 := by
  unfold View.all
  decide +kernel

private lemma row9At1920 : View.all checkKeys9 1920 384 := by
  unfold View.all
  decide +kernel

private lemma row9At2304 : View.all checkKeys9 2304 384 := by
  unfold View.all
  decide +kernel

private lemma row9At2688 : View.all checkKeys9 2688 384 := by
  unfold View.all
  decide +kernel

private lemma row9At3072 : View.all checkKeys9 3072 384 := by
  unfold View.all
  decide +kernel

private lemma row9At3456 : View.all checkKeys9 3456 384 := by
  unfold View.all
  decide +kernel

private lemma row9At3840 : View.all checkKeys9 3840 384 := by
  unfold View.all
  decide +kernel

private lemma row9At4224 : View.all checkKeys9 4224 384 := by
  unfold View.all
  decide +kernel

private lemma row9At4608 : View.all checkKeys9 4608 254 := by
  unfold View.all
  decide +kernel

private lemma allKeys9 : View.all checkKeys9 0 4862 :=
  (@View.merge checkKeys9 0 2304 2558
      (@View.merge checkKeys9 0 1152 1152
        (@View.merge checkKeys9 0 384 768
          row9At0
          (@View.merge checkKeys9 384 384 384
            row9At384
            row9At768))
        (@View.merge checkKeys9 1152 384 768
          row9At1152
          (@View.merge checkKeys9 1536 384 384
            row9At1536
            row9At1920)))
      (@View.merge checkKeys9 2304 1152 1406
        (@View.merge checkKeys9 2304 384 768
          row9At2304
          (@View.merge checkKeys9 2688 384 384
            row9At2688
            row9At3072))
        (@View.merge checkKeys9 3456 768 638
          (@View.merge checkKeys9 3456 384 384
            row9At3456
            row9At3840)
          (@View.merge checkKeys9 4224 384 254
            row9At4224
            row9At4608))))

theorem row9 : keyR9 = generated key 8 := by
  have h := View.equal (x := kv9) (y := product tagLevels 8) (n := 4862)
    allKeys9 (by decide +kernel) (by decide +kernel)
  rw [product_data, tagLevels_data, kte9] at h
  exact h

noncomputable def checkKeys10 := View.same kv10 (product tagLevels 9)

private lemma row10At0 : View.all checkKeys10 0 384 := by
  unfold View.all
  decide +kernel

private lemma row10At384 : View.all checkKeys10 384 384 := by
  unfold View.all
  decide +kernel

private lemma row10At768 : View.all checkKeys10 768 384 := by
  unfold View.all
  decide +kernel

private lemma row10At1152 : View.all checkKeys10 1152 384 := by
  unfold View.all
  decide +kernel

private lemma row10At1536 : View.all checkKeys10 1536 384 := by
  unfold View.all
  decide +kernel

private lemma row10At1920 : View.all checkKeys10 1920 384 := by
  unfold View.all
  decide +kernel

private lemma row10At2304 : View.all checkKeys10 2304 384 := by
  unfold View.all
  decide +kernel

private lemma row10At2688 : View.all checkKeys10 2688 384 := by
  unfold View.all
  decide +kernel

private lemma row10At3072 : View.all checkKeys10 3072 384 := by
  unfold View.all
  decide +kernel

private lemma row10At3456 : View.all checkKeys10 3456 384 := by
  unfold View.all
  decide +kernel

private lemma row10At3840 : View.all checkKeys10 3840 384 := by
  unfold View.all
  decide +kernel

private lemma row10At4224 : View.all checkKeys10 4224 384 := by
  unfold View.all
  decide +kernel

private lemma row10At4608 : View.all checkKeys10 4608 384 := by
  unfold View.all
  decide +kernel

private lemma row10At4992 : View.all checkKeys10 4992 384 := by
  unfold View.all
  decide +kernel

private lemma row10At5376 : View.all checkKeys10 5376 384 := by
  unfold View.all
  decide +kernel

private lemma row10At5760 : View.all checkKeys10 5760 384 := by
  unfold View.all
  decide +kernel

private lemma row10At6144 : View.all checkKeys10 6144 384 := by
  unfold View.all
  decide +kernel

private lemma row10At6528 : View.all checkKeys10 6528 384 := by
  unfold View.all
  decide +kernel

private lemma row10At6912 : View.all checkKeys10 6912 384 := by
  unfold View.all
  decide +kernel

private lemma row10At7296 : View.all checkKeys10 7296 384 := by
  unfold View.all
  decide +kernel

private lemma row10At7680 : View.all checkKeys10 7680 384 := by
  unfold View.all
  decide +kernel

private lemma row10At8064 : View.all checkKeys10 8064 384 := by
  unfold View.all
  decide +kernel

private lemma row10At8448 : View.all checkKeys10 8448 384 := by
  unfold View.all
  decide +kernel

private lemma row10At8832 : View.all checkKeys10 8832 384 := by
  unfold View.all
  decide +kernel

private lemma row10At9216 : View.all checkKeys10 9216 384 := by
  unfold View.all
  decide +kernel

private lemma row10At9600 : View.all checkKeys10 9600 384 := by
  unfold View.all
  decide +kernel

private lemma row10At9984 : View.all checkKeys10 9984 384 := by
  unfold View.all
  decide +kernel

private lemma row10At10368 : View.all checkKeys10 10368 384 := by
  unfold View.all
  decide +kernel

private lemma row10At10752 : View.all checkKeys10 10752 384 := by
  unfold View.all
  decide +kernel

private lemma row10At11136 : View.all checkKeys10 11136 384 := by
  unfold View.all
  decide +kernel

private lemma row10At11520 : View.all checkKeys10 11520 384 := by
  unfold View.all
  decide +kernel

private lemma row10At11904 : View.all checkKeys10 11904 384 := by
  unfold View.all
  decide +kernel

private lemma row10At12288 : View.all checkKeys10 12288 384 := by
  unfold View.all
  decide +kernel

private lemma row10At12672 : View.all checkKeys10 12672 384 := by
  unfold View.all
  decide +kernel

private lemma row10At13056 : View.all checkKeys10 13056 384 := by
  unfold View.all
  decide +kernel

private lemma row10At13440 : View.all checkKeys10 13440 384 := by
  unfold View.all
  decide +kernel

private lemma row10At13824 : View.all checkKeys10 13824 384 := by
  unfold View.all
  decide +kernel

private lemma row10At14208 : View.all checkKeys10 14208 384 := by
  unfold View.all
  decide +kernel

private lemma row10At14592 : View.all checkKeys10 14592 384 := by
  unfold View.all
  decide +kernel

private lemma row10At14976 : View.all checkKeys10 14976 384 := by
  unfold View.all
  decide +kernel

private lemma row10At15360 : View.all checkKeys10 15360 384 := by
  unfold View.all
  decide +kernel

private lemma row10At15744 : View.all checkKeys10 15744 384 := by
  unfold View.all
  decide +kernel

private lemma row10At16128 : View.all checkKeys10 16128 384 := by
  unfold View.all
  decide +kernel

private lemma row10At16512 : View.all checkKeys10 16512 284 := by
  unfold View.all
  decide +kernel

private lemma allKeys10 : View.all checkKeys10 0 16796 :=
  (@View.merge checkKeys10 0 8448 8348
      (@View.merge checkKeys10 0 4224 4224
        (@View.merge checkKeys10 0 1920 2304
          (@View.merge checkKeys10 0 768 1152
            (@View.merge checkKeys10 0 384 384
              row10At0
              row10At384)
            (@View.merge checkKeys10 768 384 768
              row10At768
              (@View.merge checkKeys10 1152 384 384
                row10At1152
                row10At1536)))
          (@View.merge checkKeys10 1920 1152 1152
            (@View.merge checkKeys10 1920 384 768
              row10At1920
              (@View.merge checkKeys10 2304 384 384
                row10At2304
                row10At2688))
            (@View.merge checkKeys10 3072 384 768
              row10At3072
              (@View.merge checkKeys10 3456 384 384
                row10At3456
                row10At3840))))
        (@View.merge checkKeys10 4224 1920 2304
          (@View.merge checkKeys10 4224 768 1152
            (@View.merge checkKeys10 4224 384 384
              row10At4224
              row10At4608)
            (@View.merge checkKeys10 4992 384 768
              row10At4992
              (@View.merge checkKeys10 5376 384 384
                row10At5376
                row10At5760)))
          (@View.merge checkKeys10 6144 1152 1152
            (@View.merge checkKeys10 6144 384 768
              row10At6144
              (@View.merge checkKeys10 6528 384 384
                row10At6528
                row10At6912))
            (@View.merge checkKeys10 7296 384 768
              row10At7296
              (@View.merge checkKeys10 7680 384 384
                row10At7680
                row10At8064)))))
      (@View.merge checkKeys10 8448 4224 4124
        (@View.merge checkKeys10 8448 1920 2304
          (@View.merge checkKeys10 8448 768 1152
            (@View.merge checkKeys10 8448 384 384
              row10At8448
              row10At8832)
            (@View.merge checkKeys10 9216 384 768
              row10At9216
              (@View.merge checkKeys10 9600 384 384
                row10At9600
                row10At9984)))
          (@View.merge checkKeys10 10368 1152 1152
            (@View.merge checkKeys10 10368 384 768
              row10At10368
              (@View.merge checkKeys10 10752 384 384
                row10At10752
                row10At11136))
            (@View.merge checkKeys10 11520 384 768
              row10At11520
              (@View.merge checkKeys10 11904 384 384
                row10At11904
                row10At12288))))
        (@View.merge checkKeys10 12672 1920 2204
          (@View.merge checkKeys10 12672 768 1152
            (@View.merge checkKeys10 12672 384 384
              row10At12672
              row10At13056)
            (@View.merge checkKeys10 13440 384 768
              row10At13440
              (@View.merge checkKeys10 13824 384 384
                row10At13824
                row10At14208)))
          (@View.merge checkKeys10 14592 1152 1052
            (@View.merge checkKeys10 14592 384 768
              row10At14592
              (@View.merge checkKeys10 14976 384 384
                row10At14976
                row10At15360))
            (@View.merge checkKeys10 15744 384 668
              row10At15744
              (@View.merge checkKeys10 16128 384 284
                row10At16128
                row10At16512))))))

theorem row10 : keyR10 = generated key 9 := by
  have h := View.equal (x := kv10) (y := product tagLevels 9) (n := 16796)
    allKeys10 (by decide +kernel) (by decide +kernel)
  rw [product_data, tagLevels_data, kte10] at h
  exact h

theorem tags (m : ℕ) (hm : m ≤ 10) :
    List.Forall₂ (fun f t => tag f = t) (canonForests m) (key.getD m []) := by
  refine tag_table key (n := 10) rfl ?_ m hm
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

end Av1324C30aLB.Keys
