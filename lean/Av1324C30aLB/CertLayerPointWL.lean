module

public import Av1324C30aLB.ForestViewsWL
public import Av1324C30aLB.ForestViewsY

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false

lemma cert_Ysmall_0 : checkNodesYBound 10000000000 (wlTableData.getD 0 []) (YsmallData.getD 0 []) = true := by decide +kernel

lemma cert_Ysmall_1 : checkNodesYBound 10000000000 (wlTableData.getD 1 []) (YsmallData.getD 1 []) = true := by decide +kernel

lemma cert_Ysmall_2 : checkNodesYBound 10000000000 (wlTableData.getD 2 []) (YsmallData.getD 2 []) = true := by decide +kernel

lemma cert_Ysmall_3 : checkNodesYBound 10000000000 (wlTableData.getD 3 []) (YsmallData.getD 3 []) = true := by decide +kernel

lemma cert_Ysmall_4 : checkNodesYBound 10000000000 (wlTableData.getD 4 []) (YsmallData.getD 4 []) = true := by decide +kernel

lemma cert_Ysmall_5 : checkNodesYBound 10000000000 (wlTableData.getD 5 []) (YsmallData.getD 5 []) = true := by decide +kernel

lemma cert_Ysmall_6 : checkNodesYBound 10000000000 (wlTableData.getD 6 []) (YsmallData.getD 6 []) = true := by decide +kernel

noncomputable def YsmallCert7P : WLNode → Bool :=
  fun nd => 0 < nd.fv.1 && (List.range 8).all fun k =>
    (nd.fpts.getD k ivZero).2 * 10000000000 ≤ ((YsmallData.getD 7 []).getD k 0) * nd.fv.1

noncomputable def YsmallCert7 : Nat → Bool := View.passes wlView7 YsmallCert7P

lemma YsmallCert7_0 : View.all YsmallCert7 0 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert7_1 : View.all YsmallCert7 256 173 := by
  unfold View.all
  decide +kernel

lemma YsmallCert7All : View.all YsmallCert7 0 429 :=
  (@View.merge YsmallCert7 0 256 173
      YsmallCert7_0
      YsmallCert7_1)

lemma cert_Ysmall_7 : checkNodesYBound 10000000000 (wlTableData.getD 7 []) (YsmallData.getD 7 []) = true := by
  have h := YsmallCert7All
  unfold YsmallCert7 at h
  have he := View.passed h (by decide +kernel)
  rw [wlRow7] at he
  exact he

noncomputable def YsmallCert8P : WLNode → Bool :=
  fun nd => 0 < nd.fv.1 && (List.range 8).all fun k =>
    (nd.fpts.getD k ivZero).2 * 10000000000 ≤ ((YsmallData.getD 8 []).getD k 0) * nd.fv.1

noncomputable def YsmallCert8 : Nat → Bool := View.passes wlView8 YsmallCert8P

lemma YsmallCert8_0 : View.all YsmallCert8 0 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert8_1 : View.all YsmallCert8 256 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert8_2 : View.all YsmallCert8 512 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert8_3 : View.all YsmallCert8 768 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert8_4 : View.all YsmallCert8 1024 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert8_5 : View.all YsmallCert8 1280 150 := by
  unfold View.all
  decide +kernel

lemma YsmallCert8All : View.all YsmallCert8 0 1430 :=
  (@View.merge YsmallCert8 0 768 662
      (@View.merge YsmallCert8 0 256 512
        YsmallCert8_0
        (@View.merge YsmallCert8 256 256 256
          YsmallCert8_1
          YsmallCert8_2))
      (@View.merge YsmallCert8 768 256 406
        YsmallCert8_3
        (@View.merge YsmallCert8 1024 256 150
          YsmallCert8_4
          YsmallCert8_5)))

lemma cert_Ysmall_8 : checkNodesYBound 10000000000 (wlTableData.getD 8 []) (YsmallData.getD 8 []) = true := by
  have h := YsmallCert8All
  unfold YsmallCert8 at h
  have he := View.passed h (by decide +kernel)
  rw [wlRow8] at he
  exact he

noncomputable def YsmallCert9P : WLNode → Bool :=
  fun nd => 0 < nd.fv.1 && (List.range 8).all fun k =>
    (nd.fpts.getD k ivZero).2 * 10000000000 ≤ ((YsmallData.getD 9 []).getD k 0) * nd.fv.1

noncomputable def YsmallCert9 : Nat → Bool := View.passes wlView9 YsmallCert9P

lemma YsmallCert9_0 : View.all YsmallCert9 0 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_1 : View.all YsmallCert9 256 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_2 : View.all YsmallCert9 512 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_3 : View.all YsmallCert9 768 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_4 : View.all YsmallCert9 1024 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_5 : View.all YsmallCert9 1280 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_6 : View.all YsmallCert9 1536 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_7 : View.all YsmallCert9 1792 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_8 : View.all YsmallCert9 2048 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_9 : View.all YsmallCert9 2304 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_10 : View.all YsmallCert9 2560 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_11 : View.all YsmallCert9 2816 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_12 : View.all YsmallCert9 3072 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_13 : View.all YsmallCert9 3328 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_14 : View.all YsmallCert9 3584 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_15 : View.all YsmallCert9 3840 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_16 : View.all YsmallCert9 4096 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_17 : View.all YsmallCert9 4352 256 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9_18 : View.all YsmallCert9 4608 254 := by
  unfold View.all
  decide +kernel

lemma YsmallCert9All : View.all YsmallCert9 0 4862 :=
  (@View.merge YsmallCert9 0 2304 2558
      (@View.merge YsmallCert9 0 1024 1280
        (@View.merge YsmallCert9 0 512 512
          (@View.merge YsmallCert9 0 256 256
            YsmallCert9_0
            YsmallCert9_1)
          (@View.merge YsmallCert9 512 256 256
            YsmallCert9_2
            YsmallCert9_3))
        (@View.merge YsmallCert9 1024 512 768
          (@View.merge YsmallCert9 1024 256 256
            YsmallCert9_4
            YsmallCert9_5)
          (@View.merge YsmallCert9 1536 256 512
            YsmallCert9_6
            (@View.merge YsmallCert9 1792 256 256
              YsmallCert9_7
              YsmallCert9_8))))
      (@View.merge YsmallCert9 2304 1280 1278
        (@View.merge YsmallCert9 2304 512 768
          (@View.merge YsmallCert9 2304 256 256
            YsmallCert9_9
            YsmallCert9_10)
          (@View.merge YsmallCert9 2816 256 512
            YsmallCert9_11
            (@View.merge YsmallCert9 3072 256 256
              YsmallCert9_12
              YsmallCert9_13)))
        (@View.merge YsmallCert9 3584 512 766
          (@View.merge YsmallCert9 3584 256 256
            YsmallCert9_14
            YsmallCert9_15)
          (@View.merge YsmallCert9 4096 256 510
            YsmallCert9_16
            (@View.merge YsmallCert9 4352 256 254
              YsmallCert9_17
              YsmallCert9_18)))))

lemma cert_Ysmall_9 : checkNodesYBound 10000000000 (wlTableData.getD 9 []) (YsmallData.getD 9 []) = true := by
  have h := YsmallCert9All
  unfold YsmallCert9 at h
  have he := View.passed h (by decide +kernel)
  rw [wlRow9] at he
  exact he

lemma cert_YRsmall_0 : checkNodesYBound 10000000000 (rlTableData.getD 0 []) (YRsmallData.getD 0 []) = true := by decide +kernel

lemma cert_YRsmall_1 : checkNodesYBound 10000000000 (rlTableData.getD 1 []) (YRsmallData.getD 1 []) = true := by decide +kernel

lemma cert_YRsmall_2 : checkNodesYBound 10000000000 (rlTableData.getD 2 []) (YRsmallData.getD 2 []) = true := by decide +kernel

lemma cert_YRsmall_3 : checkNodesYBound 10000000000 (rlTableData.getD 3 []) (YRsmallData.getD 3 []) = true := by decide +kernel

lemma cert_YRsmall_4 : checkNodesYBound 10000000000 (rlTableData.getD 4 []) (YRsmallData.getD 4 []) = true := by decide +kernel

lemma cert_YRsmall_5 : checkNodesYBound 10000000000 (rlTableData.getD 5 []) (YRsmallData.getD 5 []) = true := by decide +kernel

lemma cert_YRsmall_6 : checkNodesYBound 10000000000 (rlTableData.getD 6 []) (YRsmallData.getD 6 []) = true := by decide +kernel

noncomputable def YRsmallCert7P : WLNode → Bool :=
  fun nd => 0 < nd.fv.1 && (List.range 8).all fun k =>
    (nd.fpts.getD k ivZero).2 * 10000000000 ≤ ((YRsmallData.getD 7 []).getD k 0) * nd.fv.1

noncomputable def YRsmallCert7 : Nat → Bool := View.passes rlView7 YRsmallCert7P

lemma YRsmallCert7_0 : View.all YRsmallCert7 0 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert7_1 : View.all YRsmallCert7 256 173 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert7All : View.all YRsmallCert7 0 429 :=
  (@View.merge YRsmallCert7 0 256 173
      YRsmallCert7_0
      YRsmallCert7_1)

lemma cert_YRsmall_7 : checkNodesYBound 10000000000 (rlTableData.getD 7 []) (YRsmallData.getD 7 []) = true := by
  have h := YRsmallCert7All
  unfold YRsmallCert7 at h
  have he := View.passed h (by decide +kernel)
  rw [rlRow7] at he
  exact he

noncomputable def YRsmallCert8P : WLNode → Bool :=
  fun nd => 0 < nd.fv.1 && (List.range 8).all fun k =>
    (nd.fpts.getD k ivZero).2 * 10000000000 ≤ ((YRsmallData.getD 8 []).getD k 0) * nd.fv.1

noncomputable def YRsmallCert8 : Nat → Bool := View.passes rlView8 YRsmallCert8P

lemma YRsmallCert8_0 : View.all YRsmallCert8 0 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert8_1 : View.all YRsmallCert8 256 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert8_2 : View.all YRsmallCert8 512 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert8_3 : View.all YRsmallCert8 768 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert8_4 : View.all YRsmallCert8 1024 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert8_5 : View.all YRsmallCert8 1280 150 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert8All : View.all YRsmallCert8 0 1430 :=
  (@View.merge YRsmallCert8 0 768 662
      (@View.merge YRsmallCert8 0 256 512
        YRsmallCert8_0
        (@View.merge YRsmallCert8 256 256 256
          YRsmallCert8_1
          YRsmallCert8_2))
      (@View.merge YRsmallCert8 768 256 406
        YRsmallCert8_3
        (@View.merge YRsmallCert8 1024 256 150
          YRsmallCert8_4
          YRsmallCert8_5)))

lemma cert_YRsmall_8 : checkNodesYBound 10000000000 (rlTableData.getD 8 []) (YRsmallData.getD 8 []) = true := by
  have h := YRsmallCert8All
  unfold YRsmallCert8 at h
  have he := View.passed h (by decide +kernel)
  rw [rlRow8] at he
  exact he

noncomputable def YRsmallCert9P : WLNode → Bool :=
  fun nd => 0 < nd.fv.1 && (List.range 8).all fun k =>
    (nd.fpts.getD k ivZero).2 * 10000000000 ≤ ((YRsmallData.getD 9 []).getD k 0) * nd.fv.1

noncomputable def YRsmallCert9 : Nat → Bool := View.passes rlView9 YRsmallCert9P

lemma YRsmallCert9_0 : View.all YRsmallCert9 0 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_1 : View.all YRsmallCert9 256 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_2 : View.all YRsmallCert9 512 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_3 : View.all YRsmallCert9 768 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_4 : View.all YRsmallCert9 1024 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_5 : View.all YRsmallCert9 1280 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_6 : View.all YRsmallCert9 1536 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_7 : View.all YRsmallCert9 1792 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_8 : View.all YRsmallCert9 2048 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_9 : View.all YRsmallCert9 2304 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_10 : View.all YRsmallCert9 2560 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_11 : View.all YRsmallCert9 2816 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_12 : View.all YRsmallCert9 3072 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_13 : View.all YRsmallCert9 3328 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_14 : View.all YRsmallCert9 3584 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_15 : View.all YRsmallCert9 3840 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_16 : View.all YRsmallCert9 4096 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_17 : View.all YRsmallCert9 4352 256 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9_18 : View.all YRsmallCert9 4608 254 := by
  unfold View.all
  decide +kernel

lemma YRsmallCert9All : View.all YRsmallCert9 0 4862 :=
  (@View.merge YRsmallCert9 0 2304 2558
      (@View.merge YRsmallCert9 0 1024 1280
        (@View.merge YRsmallCert9 0 512 512
          (@View.merge YRsmallCert9 0 256 256
            YRsmallCert9_0
            YRsmallCert9_1)
          (@View.merge YRsmallCert9 512 256 256
            YRsmallCert9_2
            YRsmallCert9_3))
        (@View.merge YRsmallCert9 1024 512 768
          (@View.merge YRsmallCert9 1024 256 256
            YRsmallCert9_4
            YRsmallCert9_5)
          (@View.merge YRsmallCert9 1536 256 512
            YRsmallCert9_6
            (@View.merge YRsmallCert9 1792 256 256
              YRsmallCert9_7
              YRsmallCert9_8))))
      (@View.merge YRsmallCert9 2304 1280 1278
        (@View.merge YRsmallCert9 2304 512 768
          (@View.merge YRsmallCert9 2304 256 256
            YRsmallCert9_9
            YRsmallCert9_10)
          (@View.merge YRsmallCert9 2816 256 512
            YRsmallCert9_11
            (@View.merge YRsmallCert9 3072 256 256
              YRsmallCert9_12
              YRsmallCert9_13)))
        (@View.merge YRsmallCert9 3584 512 766
          (@View.merge YRsmallCert9 3584 256 256
            YRsmallCert9_14
            YRsmallCert9_15)
          (@View.merge YRsmallCert9 4096 256 510
            YRsmallCert9_16
            (@View.merge YRsmallCert9 4352 256 254
              YRsmallCert9_17
              YRsmallCert9_18)))))

lemma cert_YRsmall_9 : checkNodesYBound 10000000000 (rlTableData.getD 9 []) (YRsmallData.getD 9 []) = true := by
  have h := YRsmallCert9All
  unfold YRsmallCert9 at h
  have he := View.passed h (by decide +kernel)
  rw [rlRow9] at he
  exact he

lemma cert_y0_0 : checkY0TableSmall wlTableData y0TableData 0 = true := by decide +kernel

lemma cert_y0_1 : checkY0TableSmall wlTableData y0TableData 1 = true := by decide +kernel

lemma cert_y0_2 : checkY0TableSmall wlTableData y0TableData 2 = true := by decide +kernel

lemma cert_y0_3 : checkY0TableSmall wlTableData y0TableData 3 = true := by decide +kernel

lemma cert_y0_4 : checkY0TableSmall wlTableData y0TableData 4 = true := by decide +kernel

lemma cert_y0_5 : checkY0TableSmall wlTableData y0TableData 5 = true := by decide +kernel

lemma cert_y0_6 : checkY0TableSmall wlTableData y0TableData 6 = true := by decide +kernel

noncomputable def y0Cert7Right :=
  wlView7.map fun nd => cdiv ((nd.fpts.getD 0 ivZero).2 * S_INT) nd.fv.1

noncomputable def y0Cert7 : Nat → Bool := View.same (y0View7) y0Cert7Right

lemma y0Cert7_0 : View.all y0Cert7 0 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert7_1 : View.all y0Cert7 320 109 := by
  unfold View.all
  decide +kernel

lemma y0Cert7All : View.all y0Cert7 0 429 :=
  (@View.merge y0Cert7 0 320 109
      y0Cert7_0
      y0Cert7_1)

lemma cert_y0_7 : checkY0TableSmall wlTableData y0TableData 7 = true := by
  have h := y0Cert7All
  unfold y0Cert7 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [y0Cert7Right, View.map_data, wlRow7, y0Row7] at he
  exact beq_iff_eq.mpr he

noncomputable def y0Cert8Right :=
  wlView8.map fun nd => cdiv ((nd.fpts.getD 0 ivZero).2 * S_INT) nd.fv.1

noncomputable def y0Cert8 : Nat → Bool := View.same (y0View8) y0Cert8Right

lemma y0Cert8_0 : View.all y0Cert8 0 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert8_1 : View.all y0Cert8 320 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert8_2 : View.all y0Cert8 640 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert8_3 : View.all y0Cert8 960 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert8_4 : View.all y0Cert8 1280 150 := by
  unfold View.all
  decide +kernel

lemma y0Cert8All : View.all y0Cert8 0 1430 :=
  (@View.merge y0Cert8 0 640 790
      (@View.merge y0Cert8 0 320 320
        y0Cert8_0
        y0Cert8_1)
      (@View.merge y0Cert8 640 320 470
        y0Cert8_2
        (@View.merge y0Cert8 960 320 150
          y0Cert8_3
          y0Cert8_4)))

lemma cert_y0_8 : checkY0TableSmall wlTableData y0TableData 8 = true := by
  have h := y0Cert8All
  unfold y0Cert8 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [y0Cert8Right, View.map_data, wlRow8, y0Row8] at he
  exact beq_iff_eq.mpr he

noncomputable def y0Cert9Right :=
  wlView9.map fun nd => cdiv ((nd.fpts.getD 0 ivZero).2 * S_INT) nd.fv.1

noncomputable def y0Cert9 : Nat → Bool := View.same (y0View9) y0Cert9Right

lemma y0Cert9_0 : View.all y0Cert9 0 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_1 : View.all y0Cert9 320 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_2 : View.all y0Cert9 640 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_3 : View.all y0Cert9 960 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_4 : View.all y0Cert9 1280 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_5 : View.all y0Cert9 1600 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_6 : View.all y0Cert9 1920 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_7 : View.all y0Cert9 2240 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_8 : View.all y0Cert9 2560 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_9 : View.all y0Cert9 2880 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_10 : View.all y0Cert9 3200 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_11 : View.all y0Cert9 3520 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_12 : View.all y0Cert9 3840 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_13 : View.all y0Cert9 4160 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_14 : View.all y0Cert9 4480 320 := by
  unfold View.all
  decide +kernel

lemma y0Cert9_15 : View.all y0Cert9 4800 62 := by
  unfold View.all
  decide +kernel

lemma y0Cert9All : View.all y0Cert9 0 4862 :=
  (@View.merge y0Cert9 0 2560 2302
      (@View.merge y0Cert9 0 1280 1280
        (@View.merge y0Cert9 0 640 640
          (@View.merge y0Cert9 0 320 320
            y0Cert9_0
            y0Cert9_1)
          (@View.merge y0Cert9 640 320 320
            y0Cert9_2
            y0Cert9_3))
        (@View.merge y0Cert9 1280 640 640
          (@View.merge y0Cert9 1280 320 320
            y0Cert9_4
            y0Cert9_5)
          (@View.merge y0Cert9 1920 320 320
            y0Cert9_6
            y0Cert9_7)))
      (@View.merge y0Cert9 2560 1280 1022
        (@View.merge y0Cert9 2560 640 640
          (@View.merge y0Cert9 2560 320 320
            y0Cert9_8
            y0Cert9_9)
          (@View.merge y0Cert9 3200 320 320
            y0Cert9_10
            y0Cert9_11))
        (@View.merge y0Cert9 3840 640 382
          (@View.merge y0Cert9 3840 320 320
            y0Cert9_12
            y0Cert9_13)
          (@View.merge y0Cert9 4480 320 62
            y0Cert9_14
            y0Cert9_15))))

lemma cert_y0_9 : checkY0TableSmall wlTableData y0TableData 9 = true := by
  have h := y0Cert9All
  unfold y0Cert9 at h
  have he := View.equal h (by decide +kernel) (by decide +kernel)
  rw [y0Cert9Right, View.map_data, wlRow9, y0Row9] at he
  exact beq_iff_eq.mpr he

end Av1324C30aLB
