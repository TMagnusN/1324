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
    Saved cIvData 160213314817000 y0TableDataR0_0 rhoMirTableDataR0_0 61328785600297 := by
  unfold Saved
  decide +kernel

theorem savings0 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 0 = (true, 61328785600297) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 0 = 160213314817000 by decide +kernel]
  exact save0_0

private theorem save1_0 :
    Saved cIvData 91012496156922 y0TableDataR1_0 rhoMirTableDataR1_0 10190326791895 := by
  unfold Saved
  decide +kernel

theorem savings1 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 1 = (true, 10190326791895) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 1 = 91012496156922 by decide +kernel]
  exact save1_0

private theorem save2_0 :
    Saved cIvData 52305962787678 y0TableDataR2_0 rhoMirTableDataR2_0 2956653693498 := by
  unfold Saved
  decide +kernel

theorem savings2 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 2 = (true, 2956653693498) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 2 = 52305962787678 by decide +kernel]
  exact save2_0

private theorem save3_0 :
    Saved cIvData 30558990742357 y0TableDataR3_0 rhoMirTableDataR3_0 1007234583052 := by
  unfold Saved
  decide +kernel

theorem savings3 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 3 = (true, 1007234583052) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 3 = 30558990742357 by decide +kernel]
  exact save3_0

private theorem save4_0 :
    Saved cIvData 18261874944338 y0TableDataR4_0 rhoMirTableDataR4_0 369901814201 := by
  unfold Saved
  decide +kernel

theorem savings4 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 4 = (true, 369901814201) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 4 = 18261874944338 by decide +kernel]
  exact save4_0

private theorem save5_0 :
    Saved cIvData 11244419543269 y0TableDataR5_0 rhoMirTableDataR5_0 141597646583 := by
  unfold Saved
  decide +kernel

theorem savings5 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 5 = (true, 141597646583) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 5 = 11244419543269 by decide +kernel]
  exact save5_0

private theorem save6_0 :
    Saved cIvData 7188143740424 y0TableDataR6_0 rhoMirTableDataR6_0 16093216619 := by
  unfold Saved
  decide +kernel

private theorem save6_1 :
    Saved cIvData 7188143740424 y0TableDataR6_1 rhoMirTableDataR6_1 33069892973 := by
  unfold Saved
  decide +kernel

private theorem save6_2 :
    Saved cIvData 7188143740424 y0TableDataR6_2 rhoMirTableDataR6_2 6523191641 := by
  unfold Saved
  decide +kernel

theorem savings6 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 6 = (true, 55686301233) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 6 = 7188143740424 by decide +kernel]
  exact (joinSave save6_0
    (joinSave save6_1
      save6_2))

private theorem save7_0 :
    Saved cIvData 4801872487819 y0TableDataR7_0 rhoMirTableDataR7_0 1415471527 := by
  unfold Saved
  decide +kernel

private theorem save7_1 :
    Saved cIvData 4801872487819 y0TableDataR7_1 rhoMirTableDataR7_1 1694756131 := by
  unfold Saved
  decide +kernel

private theorem save7_2 :
    Saved cIvData 4801872487819 y0TableDataR7_2 rhoMirTableDataR7_2 2423641379 := by
  unfold Saved
  decide +kernel

private theorem save7_3 :
    Saved cIvData 4801872487819 y0TableDataR7_3 rhoMirTableDataR7_3 3699385259 := by
  unfold Saved
  decide +kernel

private theorem save7_4 :
    Saved cIvData 4801872487819 y0TableDataR7_4 rhoMirTableDataR7_4 3553409299 := by
  unfold Saved
  decide +kernel

private theorem save7_5 :
    Saved cIvData 4801872487819 y0TableDataR7_5 rhoMirTableDataR7_5 3916894010 := by
  unfold Saved
  decide +kernel

private theorem save7_6 :
    Saved cIvData 4801872487819 y0TableDataR7_6 rhoMirTableDataR7_6 5820639033 := by
  unfold Saved
  decide +kernel

theorem savings7 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 7 = (true, 22524196638) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 7 = 4801872487819 by decide +kernel]
  exact (joinSave (joinSave save7_0
      (joinSave save7_1
        save7_2))
    (joinSave (joinSave save7_3
        save7_4)
      (joinSave save7_5
        save7_6)))

private theorem save8_0 :
    Saved cIvData 3364799910756 y0TableDataR8_0 rhoMirTableDataR8_0 135126452 := by
  unfold Saved
  decide +kernel

private theorem save8_1 :
    Saved cIvData 3364799910756 y0TableDataR8_1 rhoMirTableDataR8_1 171997777 := by
  unfold Saved
  decide +kernel

private theorem save8_2 :
    Saved cIvData 3364799910756 y0TableDataR8_2 rhoMirTableDataR8_2 202503704 := by
  unfold Saved
  decide +kernel

private theorem save8_3 :
    Saved cIvData 3364799910756 y0TableDataR8_3 rhoMirTableDataR8_3 228317504 := by
  unfold Saved
  decide +kernel

private theorem save8_4 :
    Saved cIvData 3364799910756 y0TableDataR8_4 rhoMirTableDataR8_4 187672507 := by
  unfold Saved
  decide +kernel

private theorem save8_5 :
    Saved cIvData 3364799910756 y0TableDataR8_5 rhoMirTableDataR8_5 208177204 := by
  unfold Saved
  decide +kernel

private theorem save8_6 :
    Saved cIvData 3364799910756 y0TableDataR8_6 rhoMirTableDataR8_6 250294543 := by
  unfold Saved
  decide +kernel

private theorem save8_7 :
    Saved cIvData 3364799910756 y0TableDataR8_7 rhoMirTableDataR8_7 298314250 := by
  unfold Saved
  decide +kernel

private theorem save8_8 :
    Saved cIvData 3364799910756 y0TableDataR8_8 rhoMirTableDataR8_8 322541601 := by
  unfold Saved
  decide +kernel

private theorem save8_9 :
    Saved cIvData 3364799910756 y0TableDataR8_9 rhoMirTableDataR8_9 399871931 := by
  unfold Saved
  decide +kernel

private theorem save8_10 :
    Saved cIvData 3364799910756 y0TableDataR8_10 rhoMirTableDataR8_10 377459817 := by
  unfold Saved
  decide +kernel

private theorem save8_11 :
    Saved cIvData 3364799910756 y0TableDataR8_11 rhoMirTableDataR8_11 434487679 := by
  unfold Saved
  decide +kernel

private theorem save8_12 :
    Saved cIvData 3364799910756 y0TableDataR8_12 rhoMirTableDataR8_12 463507935 := by
  unfold Saved
  decide +kernel

private theorem save8_13 :
    Saved cIvData 3364799910756 y0TableDataR8_13 rhoMirTableDataR8_13 539049714 := by
  unfold Saved
  decide +kernel

private theorem save8_14 :
    Saved cIvData 3364799910756 y0TableDataR8_14 rhoMirTableDataR8_14 479185688 := by
  unfold Saved
  decide +kernel

private theorem save8_15 :
    Saved cIvData 3364799910756 y0TableDataR8_15 rhoMirTableDataR8_15 650636475 := by
  unfold Saved
  decide +kernel

private theorem save8_16 :
    Saved cIvData 3364799910756 y0TableDataR8_16 rhoMirTableDataR8_16 270248784 := by
  unfold Saved
  decide +kernel

private theorem save8_17 :
    Saved cIvData 3364799910756 y0TableDataR8_17 rhoMirTableDataR8_17 332552907 := by
  unfold Saved
  decide +kernel

private theorem save8_18 :
    Saved cIvData 3364799910756 y0TableDataR8_18 rhoMirTableDataR8_18 500141019 := by
  unfold Saved
  decide +kernel

private theorem save8_19 :
    Saved cIvData 3364799910756 y0TableDataR8_19 rhoMirTableDataR8_19 685405463 := by
  unfold Saved
  decide +kernel

private theorem save8_20 :
    Saved cIvData 3364799910756 y0TableDataR8_20 rhoMirTableDataR8_20 678417629 := by
  unfold Saved
  decide +kernel

private theorem save8_21 :
    Saved cIvData 3364799910756 y0TableDataR8_21 rhoMirTableDataR8_21 971540297 := by
  unfold Saved
  decide +kernel

private theorem save8_22 :
    Saved cIvData 3364799910756 y0TableDataR8_22 rhoMirTableDataR8_22 823859806 := by
  unfold Saved
  decide +kernel

theorem savings8 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 8 = (true, 9611310686) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 8 = 3364799910756 by decide +kernel]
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
    [(true, 61328785600297),
      (true, 10190326791895),
      (true, 2956653693498),
      (true, 1007234583052),
      (true, 369901814201),
      (true, 141597646583),
      (true, 55686301233),
      (true, 22524196638),
      (true, 9611310686),
      (true, 4604798289),
      (true, 2686474684)] := by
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
