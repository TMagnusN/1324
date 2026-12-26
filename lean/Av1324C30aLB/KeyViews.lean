module

public import Av1324C30aLB.KeyData
public import Av1324C30aLB.ForestView

@[expose] public section

namespace Av1324C30aLB.Keys

set_option Elab.async false
set_option maxHeartbeats 4000000

def product (v : List (View Tag)) (m : ℕ) : View Tag :=
  (List.range (m+1)).foldr (fun j acc =>
    ((v.getD j View.nil).cross (v.getD (m-j) View.nil) (branch j (m-j))).join acc) View.nil

theorem product_data (v : List (View Tag)) (m : ℕ) :
    (product v m).data = generated (v.map View.data) m := by
  unfold product generated
  induction List.range (m+1) with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldr_cons, List.flatMap_cons]
    simp only [View.join, View.cross, View.getD_data] at ih ⊢
    exact congrArg (List.append _) ih

noncomputable def keyLink0 : View.Link keyR0 :=
  (View.Link.leaf 1 keyR0_0 (by decide +kernel))

noncomputable def kv0 : View Tag := keyLink0.view

lemma kte0 : kv0.data = keyR0 := keyLink0.ok

noncomputable def keyLink1 : View.Link keyR1 :=
  (View.Link.leaf 1 keyR1_0 (by decide +kernel))

noncomputable def kv1 : View Tag := keyLink1.view

lemma kte1 : kv1.data = keyR1 := keyLink1.ok

noncomputable def keyLink2 : View.Link keyR2 :=
  (View.Link.leaf 2 keyR2_0 (by decide +kernel))

noncomputable def kv2 : View Tag := keyLink2.view

lemma kte2 : kv2.data = keyR2 := keyLink2.ok

noncomputable def keyLink3 : View.Link keyR3 :=
  (View.Link.leaf 5 keyR3_0 (by decide +kernel))

noncomputable def kv3 : View Tag := keyLink3.view

lemma kte3 : kv3.data = keyR3 := keyLink3.ok

noncomputable def keyLink4 : View.Link keyR4 :=
  (View.Link.leaf 14 keyR4_0 (by decide +kernel))

noncomputable def kv4 : View Tag := keyLink4.view

lemma kte4 : kv4.data = keyR4 := keyLink4.ok

noncomputable def keyLink5 : View.Link keyR5 :=
  (View.Link.leaf 42 keyR5_0 (by decide +kernel))

noncomputable def kv5 : View Tag := keyLink5.view

lemma kte5 : kv5.data = keyR5 := keyLink5.ok

noncomputable def keyLink6 : View.Link keyR6 :=
  (View.Link.join (View.Link.leaf 64 keyR6_0 (by decide +kernel))
    (View.Link.join (View.Link.leaf 64 keyR6_1 (by decide +kernel))
      (View.Link.leaf 4 keyR6_2 (by decide +kernel))))

noncomputable def kv6 : View Tag := keyLink6.view

lemma kte6 : kv6.data = keyR6 := keyLink6.ok

noncomputable def keyLink7 : View.Link keyR7 :=
  (View.Link.join (View.Link.join (View.Link.leaf 64 keyR7_0 (by decide +kernel))
      (View.Link.join (View.Link.leaf 64 keyR7_1 (by decide +kernel))
        (View.Link.leaf 64 keyR7_2 (by decide +kernel))))
    (View.Link.join (View.Link.join (View.Link.leaf 64 keyR7_3 (by decide +kernel))
        (View.Link.leaf 64 keyR7_4 (by decide +kernel)))
      (View.Link.join (View.Link.leaf 64 keyR7_5 (by decide +kernel))
        (View.Link.leaf 45 keyR7_6 (by decide +kernel)))))

noncomputable def kv7 : View Tag := keyLink7.view

lemma kte7 : kv7.data = keyR7 := keyLink7.ok

noncomputable def keyLink8 : View.Link keyR8 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR8_0 (by decide +kernel))
          (View.Link.leaf 64 keyR8_1 (by decide +kernel)))
        (View.Link.join (View.Link.leaf 64 keyR8_2 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_3 (by decide +kernel))
            (View.Link.leaf 64 keyR8_4 (by decide +kernel)))))
      (View.Link.join (View.Link.join (View.Link.leaf 64 keyR8_5 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_6 (by decide +kernel))
            (View.Link.leaf 64 keyR8_7 (by decide +kernel))))
        (View.Link.join (View.Link.leaf 64 keyR8_8 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_9 (by decide +kernel))
            (View.Link.leaf 64 keyR8_10 (by decide +kernel))))))
    (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR8_11 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_12 (by decide +kernel))
            (View.Link.leaf 64 keyR8_13 (by decide +kernel))))
        (View.Link.join (View.Link.leaf 64 keyR8_14 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_15 (by decide +kernel))
            (View.Link.leaf 64 keyR8_16 (by decide +kernel)))))
      (View.Link.join (View.Link.join (View.Link.leaf 64 keyR8_17 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_18 (by decide +kernel))
            (View.Link.leaf 64 keyR8_19 (by decide +kernel))))
        (View.Link.join (View.Link.leaf 64 keyR8_20 (by decide +kernel))
          (View.Link.join (View.Link.leaf 64 keyR8_21 (by decide +kernel))
            (View.Link.leaf 22 keyR8_22 (by decide +kernel)))))))

noncomputable def kv8 : View Tag := keyLink8.view

lemma kte8 : kv8.data = keyR8 := keyLink8.ok

noncomputable def keyLink9 : View.Link keyR9 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_0 (by decide +kernel))
              (View.Link.leaf 64 keyR9_1 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_2 (by decide +kernel))
              (View.Link.leaf 64 keyR9_3 (by decide +kernel))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_4 (by decide +kernel))
              (View.Link.leaf 64 keyR9_5 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_6 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_7 (by decide +kernel))
                (View.Link.leaf 64 keyR9_8 (by decide +kernel))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_9 (by decide +kernel))
              (View.Link.leaf 64 keyR9_10 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_11 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_12 (by decide +kernel))
                (View.Link.leaf 64 keyR9_13 (by decide +kernel)))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_14 (by decide +kernel))
              (View.Link.leaf 64 keyR9_15 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_16 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_17 (by decide +kernel))
                (View.Link.leaf 64 keyR9_18 (by decide +kernel)))))))
      (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_19 (by decide +kernel))
              (View.Link.leaf 64 keyR9_20 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_21 (by decide +kernel))
              (View.Link.leaf 64 keyR9_22 (by decide +kernel))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_23 (by decide +kernel))
              (View.Link.leaf 64 keyR9_24 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_25 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_26 (by decide +kernel))
                (View.Link.leaf 64 keyR9_27 (by decide +kernel))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_28 (by decide +kernel))
              (View.Link.leaf 64 keyR9_29 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_30 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_31 (by decide +kernel))
                (View.Link.leaf 64 keyR9_32 (by decide +kernel)))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_33 (by decide +kernel))
              (View.Link.leaf 64 keyR9_34 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_35 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_36 (by decide +kernel))
                (View.Link.leaf 64 keyR9_37 (by decide +kernel))))))))
    (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_38 (by decide +kernel))
              (View.Link.leaf 64 keyR9_39 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_40 (by decide +kernel))
              (View.Link.leaf 64 keyR9_41 (by decide +kernel))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_42 (by decide +kernel))
              (View.Link.leaf 64 keyR9_43 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_44 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_45 (by decide +kernel))
                (View.Link.leaf 64 keyR9_46 (by decide +kernel))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_47 (by decide +kernel))
              (View.Link.leaf 64 keyR9_48 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_49 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_50 (by decide +kernel))
                (View.Link.leaf 64 keyR9_51 (by decide +kernel)))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_52 (by decide +kernel))
              (View.Link.leaf 64 keyR9_53 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_54 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_55 (by decide +kernel))
                (View.Link.leaf 64 keyR9_56 (by decide +kernel)))))))
      (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_57 (by decide +kernel))
              (View.Link.leaf 64 keyR9_58 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_59 (by decide +kernel))
              (View.Link.leaf 64 keyR9_60 (by decide +kernel))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_61 (by decide +kernel))
              (View.Link.leaf 64 keyR9_62 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_63 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_64 (by decide +kernel))
                (View.Link.leaf 64 keyR9_65 (by decide +kernel))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_66 (by decide +kernel))
              (View.Link.leaf 64 keyR9_67 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_68 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_69 (by decide +kernel))
                (View.Link.leaf 64 keyR9_70 (by decide +kernel)))))
          (View.Link.join (View.Link.join (View.Link.leaf 64 keyR9_71 (by decide +kernel))
              (View.Link.leaf 64 keyR9_72 (by decide +kernel)))
            (View.Link.join (View.Link.leaf 64 keyR9_73 (by decide +kernel))
              (View.Link.join (View.Link.leaf 64 keyR9_74 (by decide +kernel))
                (View.Link.leaf 62 keyR9_75 (by decide +kernel)))))))))

noncomputable def kv9 : View Tag := keyLink9.view

lemma kte9 : kv9.data = keyR9 := keyLink9.ok

noncomputable def keyLink10 : View.Link keyR10 :=
  (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_0 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_1 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_2 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_3 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_4 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_5 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_6 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_7 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_8 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_9 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_10 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_11 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_12 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_13 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_14 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_15 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_16 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_17 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_18 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_19 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_20 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_21 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_22 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_23 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_24 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_25 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_26 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_27 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_28 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_29 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_30 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_31 (by decide +kernel)))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_32 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_33 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_34 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_35 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_36 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_37 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_38 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_39 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_40 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_41 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_42 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_43 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_44 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_45 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_46 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_47 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_48 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_49 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_50 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_51 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_52 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_53 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_54 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_55 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_56 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_57 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_58 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_59 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_60 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_61 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_62 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_63 (by decide +kernel))
                    (View.Link.leaf 64 keyR10_64 (by decide +kernel)))))))))
      (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_65 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_66 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_67 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_68 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_69 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_70 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_71 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_72 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_73 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_74 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_75 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_76 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_77 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_78 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_79 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_80 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_81 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_82 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_83 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_84 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_85 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_86 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_87 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_88 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_89 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_90 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_91 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_92 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_93 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_94 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_95 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_96 (by decide +kernel))
                    (View.Link.leaf 64 keyR10_97 (by decide +kernel))))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_98 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_99 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_100 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_101 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_102 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_103 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_104 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_105 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_106 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_107 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_108 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_109 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_110 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_111 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_112 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_113 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_114 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_115 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_116 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_117 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_118 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_119 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_120 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_121 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_122 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_123 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_124 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_125 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_126 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_127 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_128 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_129 (by decide +kernel))
                    (View.Link.leaf 64 keyR10_130 (by decide +kernel))))))))))
    (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_131 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_132 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_133 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_134 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_135 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_136 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_137 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_138 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_139 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_140 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_141 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_142 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_143 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_144 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_145 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_146 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_147 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_148 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_149 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_150 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_151 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_152 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_153 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_154 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_155 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_156 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_157 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_158 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_159 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_160 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_161 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_162 (by decide +kernel))
                    (View.Link.leaf 64 keyR10_163 (by decide +kernel))))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_164 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_165 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_166 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_167 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_168 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_169 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_170 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_171 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_172 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_173 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_174 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_175 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_176 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_177 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_178 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_179 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_180 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_181 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_182 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_183 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_184 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_185 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_186 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_187 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_188 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_189 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_190 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_191 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_192 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_193 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_194 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_195 (by decide +kernel))
                    (View.Link.leaf 64 keyR10_196 (by decide +kernel)))))))))
      (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_197 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_198 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_199 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_200 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_201 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_202 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_203 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_204 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_205 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_206 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_207 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_208 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_209 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_210 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_211 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_212 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_213 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_214 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_215 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_216 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_217 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_218 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_219 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_220 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_221 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_222 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_223 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_224 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_225 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_226 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_227 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_228 (by decide +kernel))
                    (View.Link.leaf 64 keyR10_229 (by decide +kernel))))))))
        (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_230 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_231 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_232 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_233 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_234 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_235 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_236 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_237 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_238 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_239 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_240 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_241 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_242 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_243 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_244 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_245 (by decide +kernel))))))
          (View.Link.join (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_246 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_247 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_248 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_249 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_250 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_251 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_252 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_253 (by decide +kernel)))))
            (View.Link.join (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_254 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_255 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_256 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_257 (by decide +kernel))))
              (View.Link.join (View.Link.join (View.Link.leaf 64 keyR10_258 (by decide +kernel))
                  (View.Link.leaf 64 keyR10_259 (by decide +kernel)))
                (View.Link.join (View.Link.leaf 64 keyR10_260 (by decide +kernel))
                  (View.Link.join (View.Link.leaf 64 keyR10_261 (by decide +kernel))
                    (View.Link.leaf 28 keyR10_262 (by decide +kernel)))))))))))

noncomputable def kv10 : View Tag := keyLink10.view

lemma kte10 : kv10.data = keyR10 := keyLink10.ok

noncomputable def tagLevels : List (View Tag) :=
  [kv0, kv1, kv2, kv3, kv4, kv5, kv6, kv7, kv8, kv9, kv10]

theorem tagLevels_data : tagLevels.map View.data = key := by
  simp only [tagLevels, key, List.map_cons, List.map_nil, kte0, kte1, kte2, kte3, kte4, kte5, kte6, kte7, kte8, kte9, kte10]

end Av1324C30aLB.Keys
