module

public import Av1324C30aLB.Savings
public import Av1324C30aLB.CertLPData
public import Av1324C30aLB.CertSmallWLData
public import Av1324C30aLB.CertSmallDualData
public import Av1324C30aLB.SavingsLevel9
public import Av1324C30aLB.SavingsLevel10

@[expose] public section

namespace Av1324C30aLB

set_option Elab.async false

private theorem save0_0 :
    Saved cIvData 179098737036000 y0TableDataR0_0 rhoMirTableDataR0_0 69695432342481 := by
  unfold Saved
  decide +kernel

theorem savings0 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 0 = (true, 69695432342481) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 0 = 179098737036000 by decide +kernel]
  exact save0_0

private theorem save1_0 :
    Saved cIvData 100146221110334 y0TableDataR1_0 rhoMirTableDataR1_0 11442797453939 := by
  unfold Saved
  decide +kernel

theorem savings1 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 1 = (true, 11442797453939) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 1 = 100146221110334 by decide +kernel]
  exact save1_0

private theorem save2_0 :
    Saved cIvData 56658942855966 y0TableDataR2_0 rhoMirTableDataR2_0 3281032019472 := by
  unfold Saved
  decide +kernel

theorem savings2 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 2 = (true, 3281032019472) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 2 = 56658942855966 by decide +kernel]
  exact save2_0

private theorem save3_0 :
    Saved cIvData 32598175533520 y0TableDataR3_0 rhoMirTableDataR3_0 1104762731216 := by
  unfold Saved
  decide +kernel

theorem savings3 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 3 = (true, 1104762731216) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 3 = 32598175533520 by decide +kernel]
  exact save3_0

private theorem save4_0 :
    Saved cIvData 19198572096009 y0TableDataR4_0 rhoMirTableDataR4_0 401052138545 := by
  unfold Saved
  decide +kernel

theorem savings4 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 4 = (true, 401052138545) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 4 = 19198572096009 by decide +kernel]
  exact save4_0

private theorem save5_0 :
    Saved cIvData 11665775182814 y0TableDataR5_0 rhoMirTableDataR5_0 151752823188 := by
  unfold Saved
  decide +kernel

theorem savings5 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 5 = (true, 151752823188) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 5 = 11665775182814 by decide +kernel]
  exact save5_0

private theorem save6_0 :
    Saved cIvData 7374281281192 y0TableDataR6_0 rhoMirTableDataR6_0 17094761125 := by
  unfold Saved
  decide +kernel

private theorem save6_1 :
    Saved cIvData 7374281281192 y0TableDataR6_1 rhoMirTableDataR6_1 35006959482 := by
  unfold Saved
  decide +kernel

private theorem save6_2 :
    Saved cIvData 7374281281192 y0TableDataR6_2 rhoMirTableDataR6_2 6872543796 := by
  unfold Saved
  decide +kernel

theorem savings6 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 6 = (true, 58974264403) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 6 = 7374281281192 by decide +kernel]
  exact (joinSave save6_0
    (joinSave save6_1
      save6_2))

private theorem save7_0 :
    Saved cIvData 4883809192793 y0TableDataR7_0 rhoMirTableDataR7_0 1489071914 := by
  unfold Saved
  decide +kernel

private theorem save7_1 :
    Saved cIvData 4883809192793 y0TableDataR7_1 rhoMirTableDataR7_1 1775740986 := by
  unfold Saved
  decide +kernel

private theorem save7_2 :
    Saved cIvData 4883809192793 y0TableDataR7_2 rhoMirTableDataR7_2 2540931671 := by
  unfold Saved
  decide +kernel

private theorem save7_3 :
    Saved cIvData 4883809192793 y0TableDataR7_3 rhoMirTableDataR7_3 3869772926 := by
  unfold Saved
  decide +kernel

private theorem save7_4 :
    Saved cIvData 4883809192793 y0TableDataR7_4 rhoMirTableDataR7_4 3717157362 := by
  unfold Saved
  decide +kernel

private theorem save7_5 :
    Saved cIvData 4883809192793 y0TableDataR7_5 rhoMirTableDataR7_5 4095665152 := by
  unfold Saved
  decide +kernel

private theorem save7_6 :
    Saved cIvData 4883809192793 y0TableDataR7_6 rhoMirTableDataR7_6 6066446518 := by
  unfold Saved
  decide +kernel

theorem savings7 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 7 = (true, 23554786529) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 7 = 4883809192793 by decide +kernel]
  exact (joinSave (joinSave save7_0
      (joinSave save7_1
        save7_2))
    (joinSave (joinSave save7_3
        save7_4)
      (joinSave save7_5
        save7_6)))

private theorem save8_0 :
    Saved cIvData 3402276736458 y0TableDataR8_0 rhoMirTableDataR8_0 140618743 := by
  unfold Saved
  decide +kernel

private theorem save8_1 :
    Saved cIvData 3402276736458 y0TableDataR8_1 rhoMirTableDataR8_1 178100912 := by
  unfold Saved
  decide +kernel

private theorem save8_2 :
    Saved cIvData 3402276736458 y0TableDataR8_2 rhoMirTableDataR8_2 209802764 := by
  unfold Saved
  decide +kernel

private theorem save8_3 :
    Saved cIvData 3402276736458 y0TableDataR8_3 rhoMirTableDataR8_3 236093595 := by
  unfold Saved
  decide +kernel

private theorem save8_4 :
    Saved cIvData 3402276736458 y0TableDataR8_4 rhoMirTableDataR8_4 194167316 := by
  unfold Saved
  decide +kernel

private theorem save8_5 :
    Saved cIvData 3402276736458 y0TableDataR8_5 rhoMirTableDataR8_5 215090198 := by
  unfold Saved
  decide +kernel

private theorem save8_6 :
    Saved cIvData 3402276736458 y0TableDataR8_6 rhoMirTableDataR8_6 258456415 := by
  unfold Saved
  decide +kernel

private theorem save8_7 :
    Saved cIvData 3402276736458 y0TableDataR8_7 rhoMirTableDataR8_7 308702766 := by
  unfold Saved
  decide +kernel

private theorem save8_8 :
    Saved cIvData 3402276736458 y0TableDataR8_8 rhoMirTableDataR8_8 332902756 := by
  unfold Saved
  decide +kernel

private theorem save8_9 :
    Saved cIvData 3402276736458 y0TableDataR8_9 rhoMirTableDataR8_9 412875829 := by
  unfold Saved
  decide +kernel

private theorem save8_10 :
    Saved cIvData 3402276736458 y0TableDataR8_10 rhoMirTableDataR8_10 389637379 := by
  unfold Saved
  decide +kernel

private theorem save8_11 :
    Saved cIvData 3402276736458 y0TableDataR8_11 rhoMirTableDataR8_11 448261897 := by
  unfold Saved
  decide +kernel

private theorem save8_12 :
    Saved cIvData 3402276736458 y0TableDataR8_12 rhoMirTableDataR8_12 478091992 := by
  unfold Saved
  decide +kernel

private theorem save8_13 :
    Saved cIvData 3402276736458 y0TableDataR8_13 rhoMirTableDataR8_13 555738956 := by
  unfold Saved
  decide +kernel

private theorem save8_14 :
    Saved cIvData 3402276736458 y0TableDataR8_14 rhoMirTableDataR8_14 494715772 := by
  unfold Saved
  decide +kernel

private theorem save8_15 :
    Saved cIvData 3402276736458 y0TableDataR8_15 rhoMirTableDataR8_15 670473017 := by
  unfold Saved
  decide +kernel

private theorem save8_16 :
    Saved cIvData 3402276736458 y0TableDataR8_16 rhoMirTableDataR8_16 279500563 := by
  unfold Saved
  decide +kernel

private theorem save8_17 :
    Saved cIvData 3402276736458 y0TableDataR8_17 rhoMirTableDataR8_17 343369006 := by
  unfold Saved
  decide +kernel

private theorem save8_18 :
    Saved cIvData 3402276736458 y0TableDataR8_18 rhoMirTableDataR8_18 516172282 := by
  unfold Saved
  decide +kernel

private theorem save8_19 :
    Saved cIvData 3402276736458 y0TableDataR8_19 rhoMirTableDataR8_19 706710878 := by
  unfold Saved
  decide +kernel

private theorem save8_20 :
    Saved cIvData 3402276736458 y0TableDataR8_20 rhoMirTableDataR8_20 699119780 := by
  unfold Saved
  decide +kernel

private theorem save8_21 :
    Saved cIvData 3402276736458 y0TableDataR8_21 rhoMirTableDataR8_21 1000749406 := by
  unfold Saved
  decide +kernel

private theorem save8_22 :
    Saved cIvData 3402276736458 y0TableDataR8_22 rhoMirTableDataR8_22 846387601 := by
  unfold Saved
  decide +kernel

theorem savings8 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 8 = (true, 9915739823) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 8 = 3402276736458 by decide +kernel]
  exact (joinSave (joinSave (joinSave (joinSave save8_0
          save8_1)
        (joinSave save8_2
          (joinSave save8_3
            save8_4)))
      (joinSave (joinSave save8_5
          (joinSave save8_6
            save8_7))
        (joinSave save8_8
          (joinSave save8_9
            save8_10))))
    (joinSave (joinSave (joinSave save8_11
          (joinSave save8_12
            save8_13))
        (joinSave save8_14
          (joinSave save8_15
            save8_16)))
      (joinSave (joinSave save8_17
          (joinSave save8_18
            save8_19))
        (joinSave save8_20
          (joinSave save8_21
            save8_22)))))

/-- Integer savings for each forest size, summed over the matched rows. -/
theorem savingsTable : (List.range 11).map
    (smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData) =
    [(true, 69695432342481),
      (true, 11442797453939),
      (true, 3281032019472),
      (true, 1104762731216),
      (true, 401052138545),
      (true, 151752823188),
      (true, 58974264403),
      (true, 23554786529),
      (true, 9915739823),
      (true, 4688522887),
      (true, 2710773626)] := by
  change [smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 0,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 1,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 2,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 3,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 4,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 5,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 6,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 7,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 8,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 9,
      smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 10] = _
  rw [savings0, savings1, savings2, savings3, savings4, savings5, savings6, savings7, savings8, savings9, savings10]


end Av1324C30aLB
