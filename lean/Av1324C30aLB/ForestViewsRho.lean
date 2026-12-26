module

public import Av1324C30aLB.ForestView
public import Av1324C30aLB.CertSmallDualData

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false
set_option maxHeartbeats 8000000

noncomputable def rhoLink0 : View.Link rhoTableDataR0 :=
  (View.Link.leaf 1 rhoTableDataR0_0 (by decide +kernel))

noncomputable def rhoView0 := rhoLink0.view
lemma rhoRow0 : rhoView0.data = rhoTableDataR0 := rhoLink0.ok

noncomputable def rhoLink1 : View.Link rhoTableDataR1 :=
  (View.Link.leaf 1 rhoTableDataR1_0 (by decide +kernel))

noncomputable def rhoView1 := rhoLink1.view
lemma rhoRow1 : rhoView1.data = rhoTableDataR1 := rhoLink1.ok

noncomputable def rhoLink2 : View.Link rhoTableDataR2 :=
  (View.Link.leaf 2 rhoTableDataR2_0 (by decide +kernel))

noncomputable def rhoView2 := rhoLink2.view
lemma rhoRow2 : rhoView2.data = rhoTableDataR2 := rhoLink2.ok

noncomputable def rhoLink3 : View.Link rhoTableDataR3 :=
  (View.Link.leaf 5 rhoTableDataR3_0 (by decide +kernel))

noncomputable def rhoView3 := rhoLink3.view
lemma rhoRow3 : rhoView3.data = rhoTableDataR3 := rhoLink3.ok

noncomputable def rhoLink4 : View.Link rhoTableDataR4 :=
  (View.Link.leaf 14 rhoTableDataR4_0 (by decide +kernel))

noncomputable def rhoView4 := rhoLink4.view
lemma rhoRow4 : rhoView4.data = rhoTableDataR4 := rhoLink4.ok

noncomputable def rhoLink5 : View.Link rhoTableDataR5 :=
  (View.Link.leaf 42 rhoTableDataR5_0 (by decide +kernel))

noncomputable def rhoView5 := rhoLink5.view
lemma rhoRow5 : rhoView5.data = rhoTableDataR5 := rhoLink5.ok

noncomputable def rhoLink6 : View.Link rhoTableDataR6 :=
  (View.Link.join (View.Link.leaf 64 rhoTableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 rhoTableDataR6_2 (by decide +kernel))))

noncomputable def rhoView6 := rhoLink6.view
lemma rhoRow6 : rhoView6.data = rhoTableDataR6 := rhoLink6.ok

noncomputable def rhoLink7 : View.Link rhoTableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 rhoTableDataR7_6 (by decide +kernel)))))

noncomputable def rhoView7 := rhoLink7.view
lemma rhoRow7 : rhoView7.data = rhoTableDataR7 := rhoLink7.ok

noncomputable def rhoLink8 : View.Link rhoTableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 rhoTableDataR8_22 (by decide +kernel)))))))

noncomputable def rhoView8 := rhoLink8.view
lemma rhoRow8 : rhoView8.data = rhoTableDataR8 := rhoLink8.ok

noncomputable def rhoLink9 : View.Link rhoTableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 rhoTableDataR9_75 (by decide +kernel)))))))))

noncomputable def rhoView9 := rhoLink9.view
lemma rhoRow9 : rhoView9.data = rhoTableDataR9 := rhoLink9.ok

noncomputable def rhoLink10 : View.Link rhoTableDataR10 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_0 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_2 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_4 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_6 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_7 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_8 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_9 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_10 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_11 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_12 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_13 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_14 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_15 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_16 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_17 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_18 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_19 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_20 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_21 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_22 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_23 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_24 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_25 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_26 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_27 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_28 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_30 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_31 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_32 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_33 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_34 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_35 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_36 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_37 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_38 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_39 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_40 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_41 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_42 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_43 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_44 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_45 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_46 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_47 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_48 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_49 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_50 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_51 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_52 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_54 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_55 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_56 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_57 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_58 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_59 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_60 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_61 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_62 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_63 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_64 (by decide +kernel))))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_65 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_66 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_67 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_68 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_69 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_70 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_71 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_72 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_73 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_74 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_75 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_76 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_77 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_78 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_79 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_80 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_81 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_82 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_83 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_84 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_85 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_86 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_87 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_88 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_89 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_90 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_91 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_92 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_93 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_94 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_95 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_96 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_97 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_98 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_99 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_100 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_101 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_102 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_103 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_104 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_105 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_106 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_107 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_108 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_109 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_110 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_111 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_112 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_113 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_114 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_115 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_116 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_117 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_118 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_119 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_120 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_121 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_122 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_123 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_124 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_125 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_126 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_127 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_128 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_129 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_130 (by decide +kernel)))))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_131 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_132 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_133 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_134 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_135 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_136 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_137 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_138 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_139 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_140 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_141 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_142 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_143 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_144 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_145 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_146 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_147 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_148 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_149 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_150 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_151 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_152 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_153 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_154 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_155 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_156 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_157 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_158 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_159 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_160 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_161 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_162 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_163 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_164 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_165 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_166 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_167 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_168 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_169 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_170 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_171 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_172 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_173 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_174 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_175 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_176 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_177 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_178 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_179 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_180 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_181 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_182 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_183 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_184 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_185 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_186 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_187 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_188 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_189 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_190 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_191 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_192 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_193 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_194 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_195 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_196 (by decide +kernel))))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_197 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_198 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_199 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_200 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_201 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_202 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_203 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_204 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_205 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_206 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_207 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_208 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_209 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_210 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_211 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_212 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_213 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_214 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_215 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_216 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_217 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_218 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_219 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_220 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_221 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_222 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_223 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_224 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_225 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_226 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_227 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_228 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_229 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_230 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_231 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_232 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_233 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_234 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_235 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_236 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_237 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_238 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_239 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_240 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_241 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_242 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_243 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_244 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_245 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_246 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_247 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_248 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_249 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_250 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_251 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_252 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_253 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_254 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_255 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_256 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_257 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 rhoTableDataR10_258 (by decide +kernel))
    (View.Link.leaf 64 rhoTableDataR10_259 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_260 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 rhoTableDataR10_261 (by decide +kernel))
    (View.Link.leaf 28 rhoTableDataR10_262 (by decide +kernel)))))))))))

noncomputable def rhoView10 := rhoLink10.view
lemma rhoRow10 : rhoView10.data = rhoTableDataR10 := rhoLink10.ok

noncomputable def rhoViews : List (View Int) := [rhoView0, rhoView1, rhoView2, rhoView3, rhoView4, rhoView5, rhoView6, rhoView7, rhoView8, rhoView9, rhoView10]

lemma rhoData : rhoViews.map View.data = rhoTableData := by
  simp only [rhoViews, rhoTableData, List.map_cons, List.map_nil,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, rhoRow8, rhoRow9, rhoRow10]

end Av1324C30aLB
