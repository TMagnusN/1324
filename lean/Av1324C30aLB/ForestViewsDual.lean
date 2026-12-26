module

public import Av1324C30aLB.ForestView
public import Av1324C30aLB.CertSmallDualData

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false
set_option maxHeartbeats 8000000

noncomputable def wcLink0 : View.Link wcTableDataR0 :=
  (View.Link.leaf 1 wcTableDataR0_0 (by decide +kernel))

noncomputable def wcView0 := wcLink0.view
lemma wcRow0 : wcView0.data = wcTableDataR0 := wcLink0.ok

noncomputable def wcLink1 : View.Link wcTableDataR1 :=
  (View.Link.leaf 1 wcTableDataR1_0 (by decide +kernel))

noncomputable def wcView1 := wcLink1.view
lemma wcRow1 : wcView1.data = wcTableDataR1 := wcLink1.ok

noncomputable def wcLink2 : View.Link wcTableDataR2 :=
  (View.Link.leaf 2 wcTableDataR2_0 (by decide +kernel))

noncomputable def wcView2 := wcLink2.view
lemma wcRow2 : wcView2.data = wcTableDataR2 := wcLink2.ok

noncomputable def wcLink3 : View.Link wcTableDataR3 :=
  (View.Link.leaf 5 wcTableDataR3_0 (by decide +kernel))

noncomputable def wcView3 := wcLink3.view
lemma wcRow3 : wcView3.data = wcTableDataR3 := wcLink3.ok

noncomputable def wcLink4 : View.Link wcTableDataR4 :=
  (View.Link.leaf 14 wcTableDataR4_0 (by decide +kernel))

noncomputable def wcView4 := wcLink4.view
lemma wcRow4 : wcView4.data = wcTableDataR4 := wcLink4.ok

noncomputable def wcLink5 : View.Link wcTableDataR5 :=
  (View.Link.leaf 42 wcTableDataR5_0 (by decide +kernel))

noncomputable def wcView5 := wcLink5.view
lemma wcRow5 : wcView5.data = wcTableDataR5 := wcLink5.ok

noncomputable def wcLink6 : View.Link wcTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 wcTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 wcTableDataR6_2 (by decide +kernel))))

noncomputable def wcView6 := wcLink6.view
lemma wcRow6 : wcView6.data = wcTableDataR6 := wcLink6.ok

noncomputable def wcLink7 : View.Link wcTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 wcTableDataR7_6 (by decide +kernel)))))

noncomputable def wcView7 := wcLink7.view
lemma wcRow7 : wcView7.data = wcTableDataR7 := wcLink7.ok

noncomputable def wcLink8 : View.Link wcTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wcTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wcTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wcTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 wcTableDataR8_22 (by decide +kernel)))))))

noncomputable def wcView8 := wcLink8.view
lemma wcRow8 : wcView8.data = wcTableDataR8 := wcLink8.ok

noncomputable def wcLink9 : View.Link wcTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 wcTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 wcTableDataR9_75 (by decide +kernel)))))))))

noncomputable def wcView9 := wcLink9.view
lemma wcRow9 : wcView9.data = wcTableDataR9 := wcLink9.ok

noncomputable def wcViews : List (View DualNode) := [wcView0, wcView1, wcView2, wcView3, wcView4, wcView5, wcView6, wcView7, wcView8, wcView9]

lemma wcData : wcViews.map View.data = wcTableData := by
  simp only [wcViews, wcTableData, List.map_cons, List.map_nil,
    wcRow0, wcRow1, wcRow2, wcRow3, wcRow4, wcRow5, wcRow6, wcRow7, wcRow8, wcRow9]

noncomputable def wcRLink0 : View.Link wcRTableDataR0 :=
  (View.Link.leaf 1 wcRTableDataR0_0 (by decide +kernel))

noncomputable def wcRView0 := wcRLink0.view
lemma wcRRow0 : wcRView0.data = wcRTableDataR0 := wcRLink0.ok

noncomputable def wcRLink1 : View.Link wcRTableDataR1 :=
  (View.Link.leaf 1 wcRTableDataR1_0 (by decide +kernel))

noncomputable def wcRView1 := wcRLink1.view
lemma wcRRow1 : wcRView1.data = wcRTableDataR1 := wcRLink1.ok

noncomputable def wcRLink2 : View.Link wcRTableDataR2 :=
  (View.Link.leaf 2 wcRTableDataR2_0 (by decide +kernel))

noncomputable def wcRView2 := wcRLink2.view
lemma wcRRow2 : wcRView2.data = wcRTableDataR2 := wcRLink2.ok

noncomputable def wcRLink3 : View.Link wcRTableDataR3 :=
  (View.Link.leaf 5 wcRTableDataR3_0 (by decide +kernel))

noncomputable def wcRView3 := wcRLink3.view
lemma wcRRow3 : wcRView3.data = wcRTableDataR3 := wcRLink3.ok

noncomputable def wcRLink4 : View.Link wcRTableDataR4 :=
  (View.Link.leaf 14 wcRTableDataR4_0 (by decide +kernel))

noncomputable def wcRView4 := wcRLink4.view
lemma wcRRow4 : wcRView4.data = wcRTableDataR4 := wcRLink4.ok

noncomputable def wcRLink5 : View.Link wcRTableDataR5 :=
  (View.Link.leaf 42 wcRTableDataR5_0 (by decide +kernel))

noncomputable def wcRView5 := wcRLink5.view
lemma wcRRow5 : wcRView5.data = wcRTableDataR5 := wcRLink5.ok

noncomputable def wcRLink6 : View.Link wcRTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 wcRTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 wcRTableDataR6_2 (by decide +kernel))))

noncomputable def wcRView6 := wcRLink6.view
lemma wcRRow6 : wcRView6.data = wcRTableDataR6 := wcRLink6.ok

noncomputable def wcRLink7 : View.Link wcRTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 wcRTableDataR7_6 (by decide +kernel)))))

noncomputable def wcRView7 := wcRLink7.view
lemma wcRRow7 : wcRView7.data = wcRTableDataR7 := wcRLink7.ok

noncomputable def wcRLink8 : View.Link wcRTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 wcRTableDataR8_22 (by decide +kernel)))))))

noncomputable def wcRView8 := wcRLink8.view
lemma wcRRow8 : wcRView8.data = wcRTableDataR8 := wcRLink8.ok

noncomputable def wcRLink9 : View.Link wcRTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 wcRTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 wcRTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 wcRTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 wcRTableDataR9_75 (by decide +kernel)))))))))

noncomputable def wcRView9 := wcRLink9.view
lemma wcRRow9 : wcRView9.data = wcRTableDataR9 := wcRLink9.ok

noncomputable def wcRViews : List (View DualNode) := [wcRView0, wcRView1, wcRView2, wcRView3, wcRView4, wcRView5, wcRView6, wcRView7, wcRView8, wcRView9]

lemma wcRData : wcRViews.map View.data = wcRTableData := by
  simp only [wcRViews, wcRTableData, List.map_cons, List.map_nil,
    wcRRow0, wcRRow1, wcRRow2, wcRRow3, wcRRow4, wcRRow5, wcRRow6, wcRRow7, wcRRow8, wcRRow9]

noncomputable def ofLink0 : View.Link ofTableDataR0 :=
  (View.Link.leaf 1 ofTableDataR0_0 (by decide +kernel))

noncomputable def ofView0 := ofLink0.view
lemma ofRow0 : ofView0.data = ofTableDataR0 := ofLink0.ok

noncomputable def ofLink1 : View.Link ofTableDataR1 :=
  (View.Link.leaf 1 ofTableDataR1_0 (by decide +kernel))

noncomputable def ofView1 := ofLink1.view
lemma ofRow1 : ofView1.data = ofTableDataR1 := ofLink1.ok

noncomputable def ofLink2 : View.Link ofTableDataR2 :=
  (View.Link.leaf 2 ofTableDataR2_0 (by decide +kernel))

noncomputable def ofView2 := ofLink2.view
lemma ofRow2 : ofView2.data = ofTableDataR2 := ofLink2.ok

noncomputable def ofLink3 : View.Link ofTableDataR3 :=
  (View.Link.leaf 5 ofTableDataR3_0 (by decide +kernel))

noncomputable def ofView3 := ofLink3.view
lemma ofRow3 : ofView3.data = ofTableDataR3 := ofLink3.ok

noncomputable def ofLink4 : View.Link ofTableDataR4 :=
  (View.Link.leaf 14 ofTableDataR4_0 (by decide +kernel))

noncomputable def ofView4 := ofLink4.view
lemma ofRow4 : ofView4.data = ofTableDataR4 := ofLink4.ok

noncomputable def ofLink5 : View.Link ofTableDataR5 :=
  (View.Link.leaf 42 ofTableDataR5_0 (by decide +kernel))

noncomputable def ofView5 := ofLink5.view
lemma ofRow5 : ofView5.data = ofTableDataR5 := ofLink5.ok

noncomputable def ofLink6 : View.Link ofTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 ofTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 ofTableDataR6_2 (by decide +kernel))))

noncomputable def ofView6 := ofLink6.view
lemma ofRow6 : ofView6.data = ofTableDataR6 := ofLink6.ok

noncomputable def ofLink7 : View.Link ofTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 ofTableDataR7_6 (by decide +kernel)))))

noncomputable def ofView7 := ofLink7.view
lemma ofRow7 : ofView7.data = ofTableDataR7 := ofLink7.ok

noncomputable def ofLink8 : View.Link ofTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 ofTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 ofTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 ofTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 ofTableDataR8_22 (by decide +kernel)))))))

noncomputable def ofView8 := ofLink8.view
lemma ofRow8 : ofView8.data = ofTableDataR8 := ofLink8.ok

noncomputable def ofLink9 : View.Link ofTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 ofTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 ofTableDataR9_75 (by decide +kernel)))))))))

noncomputable def ofView9 := ofLink9.view
lemma ofRow9 : ofView9.data = ofTableDataR9 := ofLink9.ok

noncomputable def ofViews : List (View DualNode) := [ofView0, ofView1, ofView2, ofView3, ofView4, ofView5, ofView6, ofView7, ofView8, ofView9]

lemma ofData : ofViews.map View.data = ofTableData := by
  simp only [ofViews, ofTableData, List.map_cons, List.map_nil,
    ofRow0, ofRow1, ofRow2, ofRow3, ofRow4, ofRow5, ofRow6, ofRow7, ofRow8, ofRow9]

noncomputable def ofRLink0 : View.Link ofRTableDataR0 :=
  (View.Link.leaf 1 ofRTableDataR0_0 (by decide +kernel))

noncomputable def ofRView0 := ofRLink0.view
lemma ofRRow0 : ofRView0.data = ofRTableDataR0 := ofRLink0.ok

noncomputable def ofRLink1 : View.Link ofRTableDataR1 :=
  (View.Link.leaf 1 ofRTableDataR1_0 (by decide +kernel))

noncomputable def ofRView1 := ofRLink1.view
lemma ofRRow1 : ofRView1.data = ofRTableDataR1 := ofRLink1.ok

noncomputable def ofRLink2 : View.Link ofRTableDataR2 :=
  (View.Link.leaf 2 ofRTableDataR2_0 (by decide +kernel))

noncomputable def ofRView2 := ofRLink2.view
lemma ofRRow2 : ofRView2.data = ofRTableDataR2 := ofRLink2.ok

noncomputable def ofRLink3 : View.Link ofRTableDataR3 :=
  (View.Link.leaf 5 ofRTableDataR3_0 (by decide +kernel))

noncomputable def ofRView3 := ofRLink3.view
lemma ofRRow3 : ofRView3.data = ofRTableDataR3 := ofRLink3.ok

noncomputable def ofRLink4 : View.Link ofRTableDataR4 :=
  (View.Link.leaf 14 ofRTableDataR4_0 (by decide +kernel))

noncomputable def ofRView4 := ofRLink4.view
lemma ofRRow4 : ofRView4.data = ofRTableDataR4 := ofRLink4.ok

noncomputable def ofRLink5 : View.Link ofRTableDataR5 :=
  (View.Link.leaf 42 ofRTableDataR5_0 (by decide +kernel))

noncomputable def ofRView5 := ofRLink5.view
lemma ofRRow5 : ofRView5.data = ofRTableDataR5 := ofRLink5.ok

noncomputable def ofRLink6 : View.Link ofRTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 ofRTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 ofRTableDataR6_2 (by decide +kernel))))

noncomputable def ofRView6 := ofRLink6.view
lemma ofRRow6 : ofRView6.data = ofRTableDataR6 := ofRLink6.ok

noncomputable def ofRLink7 : View.Link ofRTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 ofRTableDataR7_6 (by decide +kernel)))))

noncomputable def ofRView7 := ofRLink7.view
lemma ofRRow7 : ofRView7.data = ofRTableDataR7 := ofRLink7.ok

noncomputable def ofRLink8 : View.Link ofRTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 ofRTableDataR8_22 (by decide +kernel)))))))

noncomputable def ofRView8 := ofRLink8.view
lemma ofRRow8 : ofRView8.data = ofRTableDataR8 := ofRLink8.ok

noncomputable def ofRLink9 : View.Link ofRTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 ofRTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 ofRTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 ofRTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 ofRTableDataR9_75 (by decide +kernel)))))))))

noncomputable def ofRView9 := ofRLink9.view
lemma ofRRow9 : ofRView9.data = ofRTableDataR9 := ofRLink9.ok

noncomputable def ofRViews : List (View DualNode) := [ofRView0, ofRView1, ofRView2, ofRView3, ofRView4, ofRView5, ofRView6, ofRView7, ofRView8, ofRView9]

lemma ofRData : ofRViews.map View.data = ofRTableData := by
  simp only [ofRViews, ofRTableData, List.map_cons, List.map_nil,
    ofRRow0, ofRRow1, ofRRow2, ofRRow3, ofRRow4, ofRRow5, ofRRow6, ofRRow7, ofRRow8, ofRRow9]

end Av1324C30aLB
