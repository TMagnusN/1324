module

public import Av1324C30aLB.Savings
public import Av1324C30aLB.CertSmallWLData
public import Av1324C30aLB.CertSmallDualData
public import Av1324C30aLB.CertLPData

@[expose] public section
set_option Elab.async false
namespace Av1324C30aLB

theorem saving0_0 : Saved cIvData 369433680000 y0TableDataR0_0 rhoMirTableDataR0_0 65869777446 := by
  unfold Saved
  decide +kernel

theorem savings0 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 0 = (true,65869777446) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 0 = 369433680000 by decide +kernel]
  exact saving0_0

theorem saving1_0 : Saved cIvData 259990753425 y0TableDataR1_0 rhoMirTableDataR1_0 12365946131 := by
  unfold Saved
  decide +kernel

theorem savings1 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 1 = (true,12365946131) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 1 = 259990753425 by decide +kernel]
  exact saving1_0

theorem saving2_0 : Saved cIvData 184292606325 y0TableDataR2_0 rhoMirTableDataR2_0 4124807760 := by
  unfold Saved
  decide +kernel

theorem savings2 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 2 = (true,4124807760) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 2 = 184292606325 by decide +kernel]
  exact saving2_0

theorem saving3_0 : Saved cIvData 131806398460 y0TableDataR3_0 rhoMirTableDataR3_0 1642940198 := by
  unfold Saved
  decide +kernel

theorem savings3 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 3 = (true,1642940198) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 3 = 131806398460 by decide +kernel]
  exact saving3_0

theorem saving4_0 : Saved cIvData 95300452753 y0TableDataR4_0 rhoMirTableDataR4_0 718857544 := by
  unfold Saved
  decide +kernel

theorem savings4 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 4 = (true,718857544) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 4 = 95300452753 by decide +kernel]
  exact saving4_0

theorem saving5_0 : Saved cIvData 69808023255 y0TableDataR5_0 rhoMirTableDataR5_0 336645991 := by
  unfold Saved
  decide +kernel

theorem savings5 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 5 = (true,336645991) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 5 = 69808023255 by decide +kernel]
  exact saving5_0

theorem saving6_0 : Saved cIvData 51916558611 y0TableDataR6_0 rhoMirTableDataR6_0 42347220 := by
  unfold Saved
  decide +kernel

theorem saving6_1 : Saved cIvData 51916558611 y0TableDataR6_1 rhoMirTableDataR6_1 102118211 := by
  unfold Saved
  decide +kernel

theorem saving6_2 : Saved cIvData 51916558611 y0TableDataR6_2 rhoMirTableDataR6_2 24226865 := by
  unfold Saved
  decide +kernel

theorem savings6 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 6 = (true,168692296) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 6 = 51916558611 by decide +kernel]
  exact (joinSave saving6_0 (joinSave saving6_1 saving6_2))

theorem saving7_0 : Saved cIvData 39280178155 y0TableDataR7_0 rhoMirTableDataR7_0 4551067 := by
  unfold Saved
  decide +kernel

theorem saving7_1 : Saved cIvData 39280178155 y0TableDataR7_1 rhoMirTableDataR7_1 6447299 := by
  unfold Saved
  decide +kernel

theorem saving7_2 : Saved cIvData 39280178155 y0TableDataR7_2 rhoMirTableDataR7_2 9035115 := by
  unfold Saved
  decide +kernel

theorem saving7_3 : Saved cIvData 39280178155 y0TableDataR7_3 rhoMirTableDataR7_3 15018707 := by
  unfold Saved
  decide +kernel

theorem saving7_4 : Saved cIvData 39280178155 y0TableDataR7_4 rhoMirTableDataR7_4 14346903 := by
  unfold Saved
  decide +kernel

theorem saving7_5 : Saved cIvData 39280178155 y0TableDataR7_5 rhoMirTableDataR7_5 16041952 := by
  unfold Saved
  decide +kernel

theorem saving7_6 : Saved cIvData 39280178155 y0TableDataR7_6 rhoMirTableDataR7_6 26559111 := by
  unfold Saved
  decide +kernel

theorem savings7 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 7 = (true,92000154) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 7 = 39280178155 by decide +kernel]
  exact (joinSave saving7_0 (joinSave saving7_1 (joinSave saving7_2 (joinSave saving7_3 (joinSave saving7_4 (joinSave saving7_5 saving7_6))))))

theorem saving8_0 : Saved cIvData 30285228156 y0TableDataR8_0 rhoMirTableDataR8_0 608338 := by
  unfold Saved
  decide +kernel

theorem saving8_1 : Saved cIvData 30285228156 y0TableDataR8_1 rhoMirTableDataR8_1 906763 := by
  unfold Saved
  decide +kernel

theorem saving8_2 : Saved cIvData 30285228156 y0TableDataR8_2 rhoMirTableDataR8_2 1053742 := by
  unfold Saved
  decide +kernel

theorem saving8_3 : Saved cIvData 30285228156 y0TableDataR8_3 rhoMirTableDataR8_3 1257463 := by
  unfold Saved
  decide +kernel

theorem saving8_4 : Saved cIvData 30285228156 y0TableDataR8_4 rhoMirTableDataR8_4 1011803 := by
  unfold Saved
  decide +kernel

theorem saving8_5 : Saved cIvData 30285228156 y0TableDataR8_5 rhoMirTableDataR8_5 1164946 := by
  unfold Saved
  decide +kernel

theorem saving8_6 : Saved cIvData 30285228156 y0TableDataR8_6 rhoMirTableDataR8_6 1421689 := by
  unfold Saved
  decide +kernel

theorem saving8_7 : Saved cIvData 30285228156 y0TableDataR8_7 rhoMirTableDataR8_7 1609648 := by
  unfold Saved
  decide +kernel

theorem saving8_8 : Saved cIvData 30285228156 y0TableDataR8_8 rhoMirTableDataR8_8 1866675 := by
  unfold Saved
  decide +kernel

theorem saving8_9 : Saved cIvData 30285228156 y0TableDataR8_9 rhoMirTableDataR8_9 2298815 := by
  unfold Saved
  decide +kernel

theorem saving8_10 : Saved cIvData 30285228156 y0TableDataR8_10 rhoMirTableDataR8_10 2183590 := by
  unfold Saved
  decide +kernel

theorem saving8_11 : Saved cIvData 30285228156 y0TableDataR8_11 rhoMirTableDataR8_11 2549131 := by
  unfold Saved
  decide +kernel

theorem saving8_12 : Saved cIvData 30285228156 y0TableDataR8_12 rhoMirTableDataR8_12 2730266 := by
  unfold Saved
  decide +kernel

theorem saving8_13 : Saved cIvData 30285228156 y0TableDataR8_13 rhoMirTableDataR8_13 3205758 := by
  unfold Saved
  decide +kernel

theorem saving8_14 : Saved cIvData 30285228156 y0TableDataR8_14 rhoMirTableDataR8_14 2739107 := by
  unfold Saved
  decide +kernel

theorem saving8_15 : Saved cIvData 30285228156 y0TableDataR8_15 rhoMirTableDataR8_15 3893195 := by
  unfold Saved
  decide +kernel

theorem saving8_16 : Saved cIvData 30285228156 y0TableDataR8_16 rhoMirTableDataR8_16 1465157 := by
  unfold Saved
  decide +kernel

theorem saving8_17 : Saved cIvData 30285228156 y0TableDataR8_17 rhoMirTableDataR8_17 1885359 := by
  unfold Saved
  decide +kernel

theorem saving8_18 : Saved cIvData 30285228156 y0TableDataR8_18 rhoMirTableDataR8_18 2882070 := by
  unfold Saved
  decide +kernel

theorem saving8_19 : Saved cIvData 30285228156 y0TableDataR8_19 rhoMirTableDataR8_19 4042104 := by
  unfold Saved
  decide +kernel

theorem saving8_20 : Saved cIvData 30285228156 y0TableDataR8_20 rhoMirTableDataR8_20 4039628 := by
  unfold Saved
  decide +kernel

theorem saving8_21 : Saved cIvData 30285228156 y0TableDataR8_21 rhoMirTableDataR8_21 5845618 := by
  unfold Saved
  decide +kernel

theorem saving8_22 : Saved cIvData 30285228156 y0TableDataR8_22 rhoMirTableDataR8_22 5279683 := by
  unfold Saved
  decide +kernel

theorem savings8 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 8 = (true,55940548) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 8 = 30285228156 by decide +kernel]
  exact (joinSave saving8_0 (joinSave saving8_1 (joinSave saving8_2 (joinSave saving8_3 (joinSave saving8_4 (joinSave saving8_5 (joinSave saving8_6 (joinSave saving8_7 (joinSave saving8_8 (joinSave saving8_9 (joinSave saving8_10 (joinSave saving8_11 (joinSave saving8_12 (joinSave saving8_13 (joinSave saving8_14 (joinSave saving8_15 (joinSave saving8_16 (joinSave saving8_17 (joinSave saving8_18 (joinSave saving8_19 (joinSave saving8_20 (joinSave saving8_21 saving8_22))))))))))))))))))))))

theorem saving9_0 : Saved cIvData 23820827751 y0TableDataR9_0 rhoMirTableDataR9_0 99882 := by
  unfold Saved
  decide +kernel

theorem saving9_1 : Saved cIvData 23820827751 y0TableDataR9_1 rhoMirTableDataR9_1 148898 := by
  unfold Saved
  decide +kernel

theorem saving9_2 : Saved cIvData 23820827751 y0TableDataR9_2 rhoMirTableDataR9_2 173050 := by
  unfold Saved
  decide +kernel

theorem saving9_3 : Saved cIvData 23820827751 y0TableDataR9_3 rhoMirTableDataR9_3 206517 := by
  unfold Saved
  decide +kernel

theorem saving9_4 : Saved cIvData 23820827751 y0TableDataR9_4 rhoMirTableDataR9_4 166151 := by
  unfold Saved
  decide +kernel

theorem saving9_5 : Saved cIvData 23820827751 y0TableDataR9_5 rhoMirTableDataR9_5 191306 := by
  unfold Saved
  decide +kernel

theorem saving9_6 : Saved cIvData 23820827751 y0TableDataR9_6 rhoMirTableDataR9_6 226450 := by
  unfold Saved
  decide +kernel

theorem saving9_7 : Saved cIvData 23820827751 y0TableDataR9_7 rhoMirTableDataR9_7 225234 := by
  unfold Saved
  decide +kernel

theorem saving9_8 : Saved cIvData 23820827751 y0TableDataR9_8 rhoMirTableDataR9_8 260921 := by
  unfold Saved
  decide +kernel

theorem saving9_9 : Saved cIvData 23820827751 y0TableDataR9_9 rhoMirTableDataR9_9 280626 := by
  unfold Saved
  decide +kernel

theorem saving9_10 : Saved cIvData 23820827751 y0TableDataR9_10 rhoMirTableDataR9_10 254092 := by
  unfold Saved
  decide +kernel

theorem saving9_11 : Saved cIvData 23820827751 y0TableDataR9_11 rhoMirTableDataR9_11 262333 := by
  unfold Saved
  decide +kernel

theorem saving9_12 : Saved cIvData 23820827751 y0TableDataR9_12 rhoMirTableDataR9_12 251956 := by
  unfold Saved
  decide +kernel

theorem saving9_13 : Saved cIvData 23820827751 y0TableDataR9_13 rhoMirTableDataR9_13 248962 := by
  unfold Saved
  decide +kernel

theorem saving9_14 : Saved cIvData 23820827751 y0TableDataR9_14 rhoMirTableDataR9_14 229327 := by
  unfold Saved
  decide +kernel

theorem saving9_15 : Saved cIvData 23820827751 y0TableDataR9_15 rhoMirTableDataR9_15 240611 := by
  unfold Saved
  decide +kernel

theorem saving9_16 : Saved cIvData 23820827751 y0TableDataR9_16 rhoMirTableDataR9_16 168450 := by
  unfold Saved
  decide +kernel

theorem saving9_17 : Saved cIvData 23820827751 y0TableDataR9_17 rhoMirTableDataR9_17 205388 := by
  unfold Saved
  decide +kernel

theorem saving9_18 : Saved cIvData 23820827751 y0TableDataR9_18 rhoMirTableDataR9_18 252416 := by
  unfold Saved
  decide +kernel

theorem saving9_19 : Saved cIvData 23820827751 y0TableDataR9_19 rhoMirTableDataR9_19 263704 := by
  unfold Saved
  decide +kernel

theorem saving9_20 : Saved cIvData 23820827751 y0TableDataR9_20 rhoMirTableDataR9_20 241365 := by
  unfold Saved
  decide +kernel

theorem saving9_21 : Saved cIvData 23820827751 y0TableDataR9_21 rhoMirTableDataR9_21 298975 := by
  unfold Saved
  decide +kernel

theorem saving9_22 : Saved cIvData 23820827751 y0TableDataR9_22 rhoMirTableDataR9_22 302519 := by
  unfold Saved
  decide +kernel

theorem saving9_23 : Saved cIvData 23820827751 y0TableDataR9_23 rhoMirTableDataR9_23 280542 := by
  unfold Saved
  decide +kernel

theorem saving9_24 : Saved cIvData 23820827751 y0TableDataR9_24 rhoMirTableDataR9_24 367012 := by
  unfold Saved
  decide +kernel

theorem saving9_25 : Saved cIvData 23820827751 y0TableDataR9_25 rhoMirTableDataR9_25 403646 := by
  unfold Saved
  decide +kernel

theorem saving9_26 : Saved cIvData 23820827751 y0TableDataR9_26 rhoMirTableDataR9_26 414343 := by
  unfold Saved
  decide +kernel

theorem saving9_27 : Saved cIvData 23820827751 y0TableDataR9_27 rhoMirTableDataR9_27 336823 := by
  unfold Saved
  decide +kernel

theorem saving9_28 : Saved cIvData 23820827751 y0TableDataR9_28 rhoMirTableDataR9_28 475007 := by
  unfold Saved
  decide +kernel

theorem saving9_29 : Saved cIvData 23820827751 y0TableDataR9_29 rhoMirTableDataR9_29 289488 := by
  unfold Saved
  decide +kernel

theorem saving9_30 : Saved cIvData 23820827751 y0TableDataR9_30 rhoMirTableDataR9_30 339187 := by
  unfold Saved
  decide +kernel

theorem saving9_31 : Saved cIvData 23820827751 y0TableDataR9_31 rhoMirTableDataR9_31 534230 := by
  unfold Saved
  decide +kernel

theorem saving9_32 : Saved cIvData 23820827751 y0TableDataR9_32 rhoMirTableDataR9_32 676249 := by
  unfold Saved
  decide +kernel

theorem saving9_33 : Saved cIvData 23820827751 y0TableDataR9_33 rhoMirTableDataR9_33 374505 := by
  unfold Saved
  decide +kernel

theorem saving9_34 : Saved cIvData 23820827751 y0TableDataR9_34 rhoMirTableDataR9_34 409158 := by
  unfold Saved
  decide +kernel

theorem saving9_35 : Saved cIvData 23820827751 y0TableDataR9_35 rhoMirTableDataR9_35 636701 := by
  unfold Saved
  decide +kernel

theorem saving9_36 : Saved cIvData 23820827751 y0TableDataR9_36 rhoMirTableDataR9_36 681243 := by
  unfold Saved
  decide +kernel

theorem saving9_37 : Saved cIvData 23820827751 y0TableDataR9_37 rhoMirTableDataR9_37 372204 := by
  unfold Saved
  decide +kernel

theorem saving9_38 : Saved cIvData 23820827751 y0TableDataR9_38 rhoMirTableDataR9_38 616080 := by
  unfold Saved
  decide +kernel

theorem saving9_39 : Saved cIvData 23820827751 y0TableDataR9_39 rhoMirTableDataR9_39 811873 := by
  unfold Saved
  decide +kernel

theorem saving9_40 : Saved cIvData 23820827751 y0TableDataR9_40 rhoMirTableDataR9_40 341170 := by
  unfold Saved
  decide +kernel

theorem saving9_41 : Saved cIvData 23820827751 y0TableDataR9_41 rhoMirTableDataR9_41 590741 := by
  unfold Saved
  decide +kernel

theorem saving9_42 : Saved cIvData 23820827751 y0TableDataR9_42 rhoMirTableDataR9_42 1018550 := by
  unfold Saved
  decide +kernel

theorem saving9_43 : Saved cIvData 23820827751 y0TableDataR9_43 rhoMirTableDataR9_43 244766 := by
  unfold Saved
  decide +kernel

theorem saving9_44 : Saved cIvData 23820827751 y0TableDataR9_44 rhoMirTableDataR9_44 436368 := by
  unfold Saved
  decide +kernel

theorem saving9_45 : Saved cIvData 23820827751 y0TableDataR9_45 rhoMirTableDataR9_45 662276 := by
  unfold Saved
  decide +kernel

theorem saving9_46 : Saved cIvData 23820827751 y0TableDataR9_46 rhoMirTableDataR9_46 1211687 := by
  unfold Saved
  decide +kernel

theorem saving9_47 : Saved cIvData 23820827751 y0TableDataR9_47 rhoMirTableDataR9_47 219631 := by
  unfold Saved
  decide +kernel

theorem saving9_48 : Saved cIvData 23820827751 y0TableDataR9_48 rhoMirTableDataR9_48 294067 := by
  unfold Saved
  decide +kernel

theorem saving9_49 : Saved cIvData 23820827751 y0TableDataR9_49 rhoMirTableDataR9_49 438071 := by
  unfold Saved
  decide +kernel

theorem saving9_50 : Saved cIvData 23820827751 y0TableDataR9_50 rhoMirTableDataR9_50 678064 := by
  unfold Saved
  decide +kernel

theorem saving9_51 : Saved cIvData 23820827751 y0TableDataR9_51 rhoMirTableDataR9_51 698178 := by
  unfold Saved
  decide +kernel

theorem saving9_52 : Saved cIvData 23820827751 y0TableDataR9_52 rhoMirTableDataR9_52 881517 := by
  unfold Saved
  decide +kernel

theorem saving9_53 : Saved cIvData 23820827751 y0TableDataR9_53 rhoMirTableDataR9_53 1180177 := by
  unfold Saved
  decide +kernel

theorem saving9_54 : Saved cIvData 23820827751 y0TableDataR9_54 rhoMirTableDataR9_54 222863 := by
  unfold Saved
  decide +kernel

theorem saving9_55 : Saved cIvData 23820827751 y0TableDataR9_55 rhoMirTableDataR9_55 265373 := by
  unfold Saved
  decide +kernel

theorem saving9_56 : Saved cIvData 23820827751 y0TableDataR9_56 rhoMirTableDataR9_56 318443 := by
  unfold Saved
  decide +kernel

theorem saving9_57 : Saved cIvData 23820827751 y0TableDataR9_57 rhoMirTableDataR9_57 313475 := by
  unfold Saved
  decide +kernel

theorem saving9_58 : Saved cIvData 23820827751 y0TableDataR9_58 rhoMirTableDataR9_58 284343 := by
  unfold Saved
  decide +kernel

theorem saving9_59 : Saved cIvData 23820827751 y0TableDataR9_59 rhoMirTableDataR9_59 337591 := by
  unfold Saved
  decide +kernel

theorem saving9_60 : Saved cIvData 23820827751 y0TableDataR9_60 rhoMirTableDataR9_60 415053 := by
  unfold Saved
  decide +kernel

theorem saving9_61 : Saved cIvData 23820827751 y0TableDataR9_61 rhoMirTableDataR9_61 489234 := by
  unfold Saved
  decide +kernel

theorem saving9_62 : Saved cIvData 23820827751 y0TableDataR9_62 rhoMirTableDataR9_62 495573 := by
  unfold Saved
  decide +kernel

theorem saving9_63 : Saved cIvData 23820827751 y0TableDataR9_63 rhoMirTableDataR9_63 699340 := by
  unfold Saved
  decide +kernel

theorem saving9_64 : Saved cIvData 23820827751 y0TableDataR9_64 rhoMirTableDataR9_64 784051 := by
  unfold Saved
  decide +kernel

theorem saving9_65 : Saved cIvData 23820827751 y0TableDataR9_65 rhoMirTableDataR9_65 876472 := by
  unfold Saved
  decide +kernel

theorem saving9_66 : Saved cIvData 23820827751 y0TableDataR9_66 rhoMirTableDataR9_66 679250 := by
  unfold Saved
  decide +kernel

theorem saving9_67 : Saved cIvData 23820827751 y0TableDataR9_67 rhoMirTableDataR9_67 783167 := by
  unfold Saved
  decide +kernel

theorem saving9_68 : Saved cIvData 23820827751 y0TableDataR9_68 rhoMirTableDataR9_68 975631 := by
  unfold Saved
  decide +kernel

theorem saving9_69 : Saved cIvData 23820827751 y0TableDataR9_69 rhoMirTableDataR9_69 963206 := by
  unfold Saved
  decide +kernel

theorem saving9_70 : Saved cIvData 23820827751 y0TableDataR9_70 rhoMirTableDataR9_70 439259 := by
  unfold Saved
  decide +kernel

theorem saving9_71 : Saved cIvData 23820827751 y0TableDataR9_71 rhoMirTableDataR9_71 672656 := by
  unfold Saved
  decide +kernel

theorem saving9_72 : Saved cIvData 23820827751 y0TableDataR9_72 rhoMirTableDataR9_72 981643 := by
  unfold Saved
  decide +kernel

theorem saving9_73 : Saved cIvData 23820827751 y0TableDataR9_73 rhoMirTableDataR9_73 1514193 := by
  unfold Saved
  decide +kernel

theorem saving9_74 : Saved cIvData 23820827751 y0TableDataR9_74 rhoMirTableDataR9_74 975886 := by
  unfold Saved
  decide +kernel

theorem saving9_75 : Saved cIvData 23820827751 y0TableDataR9_75 rhoMirTableDataR9_75 2826754 := by
  unfold Saved
  decide +kernel

theorem savings9 : smallSavingsRowEntry cIvData A_loData lamLoTabData
    y0TableData rhoMirTableData 9 = (true,38426143) := by
  apply of_saved
  rw [show envSupLo A_loData lamLoTabData 9 = 23820827751 by decide +kernel]
  exact (joinSave saving9_0 (joinSave saving9_1 (joinSave saving9_2 (joinSave saving9_3 (joinSave saving9_4 (joinSave saving9_5 (joinSave saving9_6 (joinSave saving9_7 (joinSave saving9_8 (joinSave saving9_9 (joinSave saving9_10 (joinSave saving9_11 (joinSave saving9_12 (joinSave saving9_13 (joinSave saving9_14 (joinSave saving9_15 (joinSave saving9_16 (joinSave saving9_17 (joinSave saving9_18 (joinSave saving9_19 (joinSave saving9_20 (joinSave saving9_21 (joinSave saving9_22 (joinSave saving9_23 (joinSave saving9_24 (joinSave saving9_25 (joinSave saving9_26 (joinSave saving9_27 (joinSave saving9_28 (joinSave saving9_29 (joinSave saving9_30 (joinSave saving9_31 (joinSave saving9_32 (joinSave saving9_33 (joinSave saving9_34 (joinSave saving9_35 (joinSave saving9_36 (joinSave saving9_37 (joinSave saving9_38 (joinSave saving9_39 (joinSave saving9_40 (joinSave saving9_41 (joinSave saving9_42 (joinSave saving9_43 (joinSave saving9_44 (joinSave saving9_45 (joinSave saving9_46 (joinSave saving9_47 (joinSave saving9_48 (joinSave saving9_49 (joinSave saving9_50 (joinSave saving9_51 (joinSave saving9_52 (joinSave saving9_53 (joinSave saving9_54 (joinSave saving9_55 (joinSave saving9_56 (joinSave saving9_57 (joinSave saving9_58 (joinSave saving9_59 (joinSave saving9_60 (joinSave saving9_61 (joinSave saving9_62 (joinSave saving9_63 (joinSave saving9_64 (joinSave saving9_65 (joinSave saving9_66 (joinSave saving9_67 (joinSave saving9_68 (joinSave saving9_69 (joinSave saving9_70 (joinSave saving9_71 (joinSave saving9_72 (joinSave saving9_73 (joinSave saving9_74 saving9_75)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem savingsTable : (List.range 10).map
    (smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData) = [(true,65869777446), (true,12365946131), (true,4124807760), (true,1642940198), (true,718857544), (true,336645991), (true,168692296), (true,92000154), (true,55940548), (true,38426143)] := by
    change [smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 0, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 1, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 2, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 3, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 4, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 5, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 6, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 7, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 8, smallSavingsRowEntry cIvData A_loData lamLoTabData y0TableData rhoMirTableData 9] = _
    rw [savings0, savings1, savings2, savings3, savings4, savings5, savings6, savings7, savings8, savings9]

theorem cert_smallMargin : checkSmallDeltaAndMargin cIvData XFinalIvData A_loData A_hiData
    mu_hi_intData lamLoTabData y0TableData rhoMirTableData = true := by
  unfold checkSmallDeltaAndMargin
  rw [savingsTable]
  decide +kernel

end Av1324C30aLB
