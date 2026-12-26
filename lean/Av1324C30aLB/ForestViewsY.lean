module

public import Av1324C30aLB.ForestView
public import Av1324C30aLB.CertSmallWLData

@[expose] public section
namespace Av1324C30aLB

set_option Elab.async false
set_option maxHeartbeats 8000000

noncomputable def y0Link0 : View.Link y0TableDataR0 :=
  (View.Link.leaf 1 y0TableDataR0_0 (by decide +kernel))

noncomputable def y0View0 := y0Link0.view
lemma y0Row0 : y0View0.data = y0TableDataR0 := y0Link0.ok

noncomputable def y0Link1 : View.Link y0TableDataR1 :=
  (View.Link.leaf 1 y0TableDataR1_0 (by decide +kernel))

noncomputable def y0View1 := y0Link1.view
lemma y0Row1 : y0View1.data = y0TableDataR1 := y0Link1.ok

noncomputable def y0Link2 : View.Link y0TableDataR2 :=
  (View.Link.leaf 2 y0TableDataR2_0 (by decide +kernel))

noncomputable def y0View2 := y0Link2.view
lemma y0Row2 : y0View2.data = y0TableDataR2 := y0Link2.ok

noncomputable def y0Link3 : View.Link y0TableDataR3 :=
  (View.Link.leaf 5 y0TableDataR3_0 (by decide +kernel))

noncomputable def y0View3 := y0Link3.view
lemma y0Row3 : y0View3.data = y0TableDataR3 := y0Link3.ok

noncomputable def y0Link4 : View.Link y0TableDataR4 :=
  (View.Link.leaf 14 y0TableDataR4_0 (by decide +kernel))

noncomputable def y0View4 := y0Link4.view
lemma y0Row4 : y0View4.data = y0TableDataR4 := y0Link4.ok

noncomputable def y0Link5 : View.Link y0TableDataR5 :=
  (View.Link.leaf 42 y0TableDataR5_0 (by decide +kernel))

noncomputable def y0View5 := y0Link5.view
lemma y0Row5 : y0View5.data = y0TableDataR5 := y0Link5.ok

noncomputable def y0Link6 : View.Link y0TableDataR6 :=
  (View.Link.join (View.Link.leaf 64 y0TableDataR6_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR6_1 (by decide +kernel))
    (View.Link.leaf 4 y0TableDataR6_2 (by decide +kernel))))

noncomputable def y0View6 := y0Link6.view
lemma y0Row6 : y0View6.data = y0TableDataR6 := y0Link6.ok

noncomputable def y0Link7 : View.Link y0TableDataR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR7_0 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR7_1 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR7_2 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR7_3 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR7_4 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR7_5 (by decide +kernel))
    (View.Link.leaf 45 y0TableDataR7_6 (by decide +kernel)))))

noncomputable def y0View7 := y0Link7.view
lemma y0Row7 : y0View7.data = y0TableDataR7 := y0Link7.ok

noncomputable def y0Link8 : View.Link y0TableDataR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR8_0 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR8_2 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_3 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_4 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR8_5 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_6 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_7 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 y0TableDataR8_8 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_9 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_10 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR8_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_12 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_13 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 y0TableDataR8_14 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_15 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_16 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR8_17 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_18 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR8_19 (by decide +kernel)))) (View.Link.join (View.Link.leaf 64 y0TableDataR8_20 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR8_21 (by decide +kernel))
    (View.Link.leaf 22 y0TableDataR8_22 (by decide +kernel)))))))

noncomputable def y0View8 := y0Link8.view
lemma y0Row8 : y0View8.data = y0TableDataR8 := y0Link8.ok

noncomputable def y0Link9 : View.Link y0TableDataR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_0 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_2 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_4 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_6 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_7 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_8 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_9 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_10 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_11 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_12 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_13 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_14 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_15 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_16 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_17 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_18 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_19 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_20 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_21 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_22 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_23 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_24 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_25 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_26 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_27 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_28 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_30 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_31 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_32 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_33 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_34 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_35 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_36 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_37 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_38 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_39 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_40 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_41 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_42 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_43 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_44 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_45 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_46 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_47 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_48 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_49 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_50 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_51 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_52 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_54 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_55 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_56 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_57 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_58 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_59 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_60 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_61 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_62 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_63 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_64 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_65 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_66 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_67 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_68 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_69 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_70 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR9_71 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR9_72 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR9_73 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR9_74 (by decide +kernel))
    (View.Link.leaf 62 y0TableDataR9_75 (by decide +kernel)))))))))

noncomputable def y0View9 := y0Link9.view
lemma y0Row9 : y0View9.data = y0TableDataR9 := y0Link9.ok

noncomputable def y0Link10 : View.Link y0TableDataR10 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_0 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_1 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_2 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_3 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_4 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_5 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_6 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_7 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_8 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_9 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_10 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_11 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_12 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_13 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_14 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_15 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_16 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_17 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_18 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_19 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_20 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_21 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_22 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_23 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_24 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_25 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_26 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_27 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_28 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_29 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_30 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_31 (by decide +kernel))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_32 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_33 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_34 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_35 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_36 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_37 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_38 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_39 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_40 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_41 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_42 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_43 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_44 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_45 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_46 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_47 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_48 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_49 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_50 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_51 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_52 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_53 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_54 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_55 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_56 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_57 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_58 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_59 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_60 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_61 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_62 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_63 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_64 (by decide +kernel))))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_65 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_66 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_67 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_68 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_69 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_70 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_71 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_72 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_73 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_74 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_75 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_76 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_77 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_78 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_79 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_80 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_81 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_82 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_83 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_84 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_85 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_86 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_87 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_88 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_89 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_90 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_91 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_92 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_93 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_94 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_95 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_96 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_97 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_98 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_99 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_100 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_101 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_102 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_103 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_104 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_105 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_106 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_107 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_108 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_109 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_110 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_111 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_112 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_113 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_114 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_115 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_116 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_117 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_118 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_119 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_120 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_121 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_122 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_123 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_124 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_125 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_126 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_127 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_128 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_129 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_130 (by decide +kernel)))))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_131 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_132 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_133 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_134 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_135 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_136 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_137 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_138 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_139 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_140 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_141 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_142 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_143 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_144 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_145 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_146 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_147 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_148 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_149 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_150 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_151 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_152 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_153 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_154 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_155 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_156 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_157 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_158 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_159 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_160 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_161 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_162 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_163 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_164 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_165 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_166 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_167 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_168 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_169 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_170 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_171 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_172 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_173 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_174 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_175 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_176 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_177 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_178 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_179 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_180 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_181 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_182 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_183 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_184 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_185 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_186 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_187 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_188 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_189 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_190 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_191 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_192 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_193 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_194 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_195 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_196 (by decide +kernel))))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_197 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_198 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_199 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_200 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_201 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_202 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_203 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_204 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_205 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_206 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_207 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_208 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_209 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_210 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_211 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_212 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_213 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_214 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_215 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_216 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_217 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_218 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_219 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_220 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_221 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_222 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_223 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_224 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_225 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_226 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_227 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_228 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_229 (by decide +kernel)))))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_230 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_231 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_232 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_233 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_234 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_235 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_236 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_237 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_238 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_239 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_240 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_241 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_242 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_243 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_244 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_245 (by decide +kernel)))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_246 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_247 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_248 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_249 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_250 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_251 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_252 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_253 (by decide +kernel))))) (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_254 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_255 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_256 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_257 (by decide +kernel)))) (View.Link.join (View.Link.join (View.Link.leaf 64 y0TableDataR10_258 (by decide +kernel))
    (View.Link.leaf 64 y0TableDataR10_259 (by decide +kernel))) (View.Link.join (View.Link.leaf 64 y0TableDataR10_260 (by decide +kernel)) (View.Link.join (View.Link.leaf 64 y0TableDataR10_261 (by decide +kernel))
    (View.Link.leaf 28 y0TableDataR10_262 (by decide +kernel)))))))))))

noncomputable def y0View10 := y0Link10.view
lemma y0Row10 : y0View10.data = y0TableDataR10 := y0Link10.ok

noncomputable def y0Views : List (View Int) := [y0View0, y0View1, y0View2, y0View3, y0View4, y0View5, y0View6, y0View7, y0View8, y0View9, y0View10]

lemma y0Data : y0Views.map View.data = y0TableData := by
  simp only [y0Views, y0TableData, List.map_cons, List.map_nil,
    y0Row0, y0Row1, y0Row2, y0Row3, y0Row4, y0Row5, y0Row6, y0Row7, y0Row8, y0Row9, y0Row10]

end Av1324C30aLB
