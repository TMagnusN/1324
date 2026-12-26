module

public import Av1324C30aLB.ForestView
public import Av1324C30aLB.CertSmallWLData

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false
set_option maxHeartbeats 8000000

noncomputable def wlLink0 : View.Link wlTableDataR0 :=
  (View.Link.leaf 1 wlTableDataR0_0 (by decide +kernel))

noncomputable def wlView0 := wlLink0.view
lemma wlRow0 : wlView0.data = wlTableDataR0 := wlLink0.ok

noncomputable def wlLink1 : View.Link wlTableDataR1 :=
  (View.Link.leaf 1 wlTableDataR1_0 (by decide +kernel))

noncomputable def wlView1 := wlLink1.view
lemma wlRow1 : wlView1.data = wlTableDataR1 := wlLink1.ok

noncomputable def wlLink2 : View.Link wlTableDataR2 :=
  (View.Link.leaf 2 wlTableDataR2_0 (by decide +kernel))

noncomputable def wlView2 := wlLink2.view
lemma wlRow2 : wlView2.data = wlTableDataR2 := wlLink2.ok

noncomputable def wlLink3 : View.Link wlTableDataR3 :=
  (View.Link.leaf 5 wlTableDataR3_0 (by decide +kernel))

noncomputable def wlView3 := wlLink3.view
lemma wlRow3 : wlView3.data = wlTableDataR3 := wlLink3.ok

noncomputable def wlLink4 : View.Link wlTableDataR4 :=
  (View.Link.leaf 14 wlTableDataR4_0 (by decide +kernel))

noncomputable def wlView4 := wlLink4.view
lemma wlRow4 : wlView4.data = wlTableDataR4 := wlLink4.ok

noncomputable def wlLink5 : View.Link wlTableDataR5 :=
  (View.Link.leaf 42 wlTableDataR5_0 (by decide +kernel))

noncomputable def wlView5 := wlLink5.view
lemma wlRow5 : wlView5.data = wlTableDataR5 := wlLink5.ok

noncomputable def wlLink6 : View.Link wlTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 wlTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 wlTableDataR6_2 (by decide +kernel))))

noncomputable def wlView6 := wlLink6.view
lemma wlRow6 : wlView6.data = wlTableDataR6 := wlLink6.ok

noncomputable def wlLink7 : View.Link wlTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 wlTableDataR7_6 (by decide +kernel)))))

noncomputable def wlView7 := wlLink7.view
lemma wlRow7 : wlView7.data = wlTableDataR7 := wlLink7.ok

noncomputable def wlLink8 : View.Link wlTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wlTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wlTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wlTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 wlTableDataR8_22 (by decide +kernel)))))))

noncomputable def wlView8 := wlLink8.view
lemma wlRow8 : wlView8.data = wlTableDataR8 := wlLink8.ok

noncomputable def wlLink9 : View.Link wlTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wlTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 wlTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wlTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wlTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 wlTableDataR9_75 (by decide +kernel)))))))))

noncomputable def wlView9 := wlLink9.view
lemma wlRow9 : wlView9.data = wlTableDataR9 := wlLink9.ok

noncomputable def wlViews : List (View WLNode) := [wlView0, wlView1, wlView2, wlView3, wlView4, wlView5, wlView6, wlView7, wlView8, wlView9]

lemma wlData : wlViews.map View.data = wlTableData := by
  simp only [wlViews, wlTableData, List.map_cons, List.map_nil,
    wlRow0, wlRow1, wlRow2, wlRow3, wlRow4, wlRow5, wlRow6, wlRow7, wlRow8, wlRow9]

noncomputable def rlLink0 : View.Link rlTableDataR0 :=
  (View.Link.leaf 1 rlTableDataR0_0 (by decide +kernel))

noncomputable def rlView0 := rlLink0.view
lemma rlRow0 : rlView0.data = rlTableDataR0 := rlLink0.ok

noncomputable def rlLink1 : View.Link rlTableDataR1 :=
  (View.Link.leaf 1 rlTableDataR1_0 (by decide +kernel))

noncomputable def rlView1 := rlLink1.view
lemma rlRow1 : rlView1.data = rlTableDataR1 := rlLink1.ok

noncomputable def rlLink2 : View.Link rlTableDataR2 :=
  (View.Link.leaf 2 rlTableDataR2_0 (by decide +kernel))

noncomputable def rlView2 := rlLink2.view
lemma rlRow2 : rlView2.data = rlTableDataR2 := rlLink2.ok

noncomputable def rlLink3 : View.Link rlTableDataR3 :=
  (View.Link.leaf 5 rlTableDataR3_0 (by decide +kernel))

noncomputable def rlView3 := rlLink3.view
lemma rlRow3 : rlView3.data = rlTableDataR3 := rlLink3.ok

noncomputable def rlLink4 : View.Link rlTableDataR4 :=
  (View.Link.leaf 14 rlTableDataR4_0 (by decide +kernel))

noncomputable def rlView4 := rlLink4.view
lemma rlRow4 : rlView4.data = rlTableDataR4 := rlLink4.ok

noncomputable def rlLink5 : View.Link rlTableDataR5 :=
  (View.Link.leaf 42 rlTableDataR5_0 (by decide +kernel))

noncomputable def rlView5 := rlLink5.view
lemma rlRow5 : rlView5.data = rlTableDataR5 := rlLink5.ok

noncomputable def rlLink6 : View.Link rlTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 rlTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 rlTableDataR6_2 (by decide +kernel))))

noncomputable def rlView6 := rlLink6.view
lemma rlRow6 : rlView6.data = rlTableDataR6 := rlLink6.ok

noncomputable def rlLink7 : View.Link rlTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 rlTableDataR7_6 (by decide +kernel)))))

noncomputable def rlView7 := rlLink7.view
lemma rlRow7 : rlView7.data = rlTableDataR7 := rlLink7.ok

noncomputable def rlLink8 : View.Link rlTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 rlTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 rlTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 rlTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 rlTableDataR8_22 (by decide +kernel)))))))

noncomputable def rlView8 := rlLink8.view
lemma rlRow8 : rlView8.data = rlTableDataR8 := rlLink8.ok

noncomputable def rlLink9 : View.Link rlTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rlTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 rlTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rlTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rlTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 rlTableDataR9_75 (by decide +kernel)))))))))

noncomputable def rlView9 := rlLink9.view
lemma rlRow9 : rlView9.data = rlTableDataR9 := rlLink9.ok

noncomputable def rlViews : List (View WLNode) := [rlView0, rlView1, rlView2, rlView3, rlView4, rlView5, rlView6, rlView7, rlView8, rlView9]

lemma rlData : rlViews.map View.data = rlTableData := by
  simp only [rlViews, rlTableData, List.map_cons, List.map_nil,
    rlRow0, rlRow1, rlRow2, rlRow3, rlRow4, rlRow5, rlRow6, rlRow7, rlRow8, rlRow9]

end Av1324C30aLB
