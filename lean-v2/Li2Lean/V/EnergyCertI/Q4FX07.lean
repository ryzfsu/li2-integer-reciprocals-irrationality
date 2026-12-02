/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
/-
Generated certificate data
from v13 `v-reference-data.tex` (sha256 e3983e04...cd9b).  elaborated.
-/

public import Li2Lean.V.EnergyCertI.Q4Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 1092..1117 of piece `x` (q = 4). -/
def q4F_x_042_b : List QF := [
  (202061, 204800), (505277, 512000), (1010803, 1024000), (252763, 256000),
  (1011301, 1024000), (20231, 20480), (1011799, 1024000), (63253, 64000),
  (1012297, 1024000), (506273, 512000), (202559, 204800), (253261, 256000),
  (1013293, 1024000), (506771, 512000), (1013791, 1024000), (25351, 25600),
  (1014289, 1024000), (507269, 512000), (1014787, 1024000), (253759, 256000),
  (203057, 204800), (507767, 512000), (1015783, 1024000), (31751, 32000),
  (1016281, 1024000), (101653, 102400), (1016779, 1024000)]

private theorem root088_m3_q4F_x_042_cell000 :
    qlt (202061, 204800) (505277, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (202061, 204800) (505277, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell001 :
    qlt (505277, 512000) (1010803, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (505277, 512000) (1010803, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell002 :
    qlt (1010803, 1024000) (252763, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1010803, 1024000) (252763, 256000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell003 :
    qlt (252763, 256000) (1011301, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (252763, 256000) (1011301, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell004 :
    qlt (1011301, 1024000) (20231, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1011301, 1024000) (20231, 20480)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell005 :
    qlt (20231, 20480) (1011799, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (20231, 20480) (1011799, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell006 :
    qlt (1011799, 1024000) (63253, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1011799, 1024000) (63253, 64000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell007 :
    qlt (63253, 64000) (1012297, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (63253, 64000) (1012297, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell008 :
    qlt (1012297, 1024000) (506273, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1012297, 1024000) (506273, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell009 :
    qlt (506273, 512000) (202559, 204800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (506273, 512000) (202559, 204800)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell010 :
    qlt (202559, 204800) (253261, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (202559, 204800) (253261, 256000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell011 :
    qlt (253261, 256000) (1013293, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (253261, 256000) (1013293, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell012 :
    qlt (1013293, 1024000) (506771, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1013293, 1024000) (506771, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell013 :
    qlt (506771, 512000) (1013791, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (506771, 512000) (1013791, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell014 :
    qlt (1013791, 1024000) (25351, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1013791, 1024000) (25351, 25600)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell015 :
    qlt (25351, 25600) (1014289, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (25351, 25600) (1014289, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell016 :
    qlt (1014289, 1024000) (507269, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1014289, 1024000) (507269, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell017 :
    qlt (507269, 512000) (1014787, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (507269, 512000) (1014787, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell018 :
    qlt (1014787, 1024000) (253759, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1014787, 1024000) (253759, 256000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell019 :
    qlt (253759, 256000) (203057, 204800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (253759, 256000) (203057, 204800)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell020 :
    qlt (203057, 204800) (507767, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (203057, 204800) (507767, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell021 :
    qlt (507767, 512000) (1015783, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (507767, 512000) (1015783, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell022 :
    qlt (1015783, 1024000) (31751, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1015783, 1024000) (31751, 32000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell023 :
    qlt (31751, 32000) (1016281, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (31751, 32000) (1016281, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell024 :
    qlt (1016281, 1024000) (101653, 102400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1016281, 1024000) (101653, 102400)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_042_cell025 :
    qlt (101653, 102400) (1016779, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (101653, 102400) (1016779, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q4F_x_042 :
    cellsOK (fieldUB q4D 4 vLogRF .x) (kxQ 4) q4F_x_042_b = true := by
  simp only [q4F_x_042_b, cellsOK, root088_m3_q4F_x_042_cell000.1, root088_m3_q4F_x_042_cell000.2, root088_m3_q4F_x_042_cell001.1, root088_m3_q4F_x_042_cell001.2, root088_m3_q4F_x_042_cell002.1, root088_m3_q4F_x_042_cell002.2, root088_m3_q4F_x_042_cell003.1, root088_m3_q4F_x_042_cell003.2, root088_m3_q4F_x_042_cell004.1, root088_m3_q4F_x_042_cell004.2, root088_m3_q4F_x_042_cell005.1, root088_m3_q4F_x_042_cell005.2, root088_m3_q4F_x_042_cell006.1, root088_m3_q4F_x_042_cell006.2, root088_m3_q4F_x_042_cell007.1, root088_m3_q4F_x_042_cell007.2, root088_m3_q4F_x_042_cell008.1, root088_m3_q4F_x_042_cell008.2, root088_m3_q4F_x_042_cell009.1, root088_m3_q4F_x_042_cell009.2, root088_m3_q4F_x_042_cell010.1, root088_m3_q4F_x_042_cell010.2, root088_m3_q4F_x_042_cell011.1, root088_m3_q4F_x_042_cell011.2, root088_m3_q4F_x_042_cell012.1, root088_m3_q4F_x_042_cell012.2, root088_m3_q4F_x_042_cell013.1, root088_m3_q4F_x_042_cell013.2, root088_m3_q4F_x_042_cell014.1, root088_m3_q4F_x_042_cell014.2, root088_m3_q4F_x_042_cell015.1, root088_m3_q4F_x_042_cell015.2, root088_m3_q4F_x_042_cell016.1, root088_m3_q4F_x_042_cell016.2, root088_m3_q4F_x_042_cell017.1, root088_m3_q4F_x_042_cell017.2, root088_m3_q4F_x_042_cell018.1, root088_m3_q4F_x_042_cell018.2, root088_m3_q4F_x_042_cell019.1, root088_m3_q4F_x_042_cell019.2, root088_m3_q4F_x_042_cell020.1, root088_m3_q4F_x_042_cell020.2, root088_m3_q4F_x_042_cell021.1, root088_m3_q4F_x_042_cell021.2, root088_m3_q4F_x_042_cell022.1, root088_m3_q4F_x_042_cell022.2, root088_m3_q4F_x_042_cell023.1, root088_m3_q4F_x_042_cell023.2, root088_m3_q4F_x_042_cell024.1, root088_m3_q4F_x_042_cell024.2, root088_m3_q4F_x_042_cell025.1, root088_m3_q4F_x_042_cell025.2, Bool.true_and]

/-- Breakpoints of cells 1118..1143 of piece `x` (q = 4). -/
def q4F_x_043_b : List QF := [
  (1016779, 1024000), (254257, 256000), (1017277, 1024000), (508763, 512000),
  (40711, 40960), (127253, 128000), (2036297, 2048000), (1018273, 1024000),
  (407359, 409600), (509261, 512000), (2037293, 2048000), (1018771, 1024000),
  (2037791, 2048000), (50951, 51200), (2038289, 2048000), (1019269, 1024000),
  (509759, 512000), (1019767, 1024000), (63751, 64000), (204053, 204800),
  (510257, 512000), (1020763, 1024000), (255253, 256000), (2042273, 2048000),
  (1021261, 1024000), (2042771, 2048000), (102151, 102400)]

private theorem root088_m3_q4F_x_043_cell000 :
    qlt (1016779, 1024000) (254257, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1016779, 1024000) (254257, 256000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell001 :
    qlt (254257, 256000) (1017277, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (254257, 256000) (1017277, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell002 :
    qlt (1017277, 1024000) (508763, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1017277, 1024000) (508763, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell003 :
    qlt (508763, 512000) (40711, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (508763, 512000) (40711, 40960)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell004 :
    qlt (40711, 40960) (127253, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (40711, 40960) (127253, 128000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell005 :
    qlt (127253, 128000) (2036297, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (127253, 128000) (2036297, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell006 :
    qlt (2036297, 2048000) (1018273, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2036297, 2048000) (1018273, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell007 :
    qlt (1018273, 1024000) (407359, 409600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1018273, 1024000) (407359, 409600)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell008 :
    qlt (407359, 409600) (509261, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (407359, 409600) (509261, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell009 :
    qlt (509261, 512000) (2037293, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (509261, 512000) (2037293, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell010 :
    qlt (2037293, 2048000) (1018771, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2037293, 2048000) (1018771, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell011 :
    qlt (1018771, 1024000) (2037791, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1018771, 1024000) (2037791, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell012 :
    qlt (2037791, 2048000) (50951, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2037791, 2048000) (50951, 51200)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell013 :
    qlt (50951, 51200) (2038289, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (50951, 51200) (2038289, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell014 :
    qlt (2038289, 2048000) (1019269, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2038289, 2048000) (1019269, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell015 :
    qlt (1019269, 1024000) (509759, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1019269, 1024000) (509759, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell016 :
    qlt (509759, 512000) (1019767, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (509759, 512000) (1019767, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell017 :
    qlt (1019767, 1024000) (63751, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1019767, 1024000) (63751, 64000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell018 :
    qlt (63751, 64000) (204053, 204800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (63751, 64000) (204053, 204800)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell019 :
    qlt (204053, 204800) (510257, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (204053, 204800) (510257, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell020 :
    qlt (510257, 512000) (1020763, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (510257, 512000) (1020763, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell021 :
    qlt (1020763, 1024000) (255253, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1020763, 1024000) (255253, 256000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell022 :
    qlt (255253, 256000) (2042273, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (255253, 256000) (2042273, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell023 :
    qlt (2042273, 2048000) (1021261, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2042273, 2048000) (1021261, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell024 :
    qlt (1021261, 1024000) (2042771, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1021261, 1024000) (2042771, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_043_cell025 :
    qlt (2042771, 2048000) (102151, 102400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2042771, 2048000) (102151, 102400)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q4F_x_043 :
    cellsOK (fieldUB q4D 4 vLogRF .x) (kxQ 4) q4F_x_043_b = true := by
  simp only [q4F_x_043_b, cellsOK, root088_m3_q4F_x_043_cell000.1, root088_m3_q4F_x_043_cell000.2, root088_m3_q4F_x_043_cell001.1, root088_m3_q4F_x_043_cell001.2, root088_m3_q4F_x_043_cell002.1, root088_m3_q4F_x_043_cell002.2, root088_m3_q4F_x_043_cell003.1, root088_m3_q4F_x_043_cell003.2, root088_m3_q4F_x_043_cell004.1, root088_m3_q4F_x_043_cell004.2, root088_m3_q4F_x_043_cell005.1, root088_m3_q4F_x_043_cell005.2, root088_m3_q4F_x_043_cell006.1, root088_m3_q4F_x_043_cell006.2, root088_m3_q4F_x_043_cell007.1, root088_m3_q4F_x_043_cell007.2, root088_m3_q4F_x_043_cell008.1, root088_m3_q4F_x_043_cell008.2, root088_m3_q4F_x_043_cell009.1, root088_m3_q4F_x_043_cell009.2, root088_m3_q4F_x_043_cell010.1, root088_m3_q4F_x_043_cell010.2, root088_m3_q4F_x_043_cell011.1, root088_m3_q4F_x_043_cell011.2, root088_m3_q4F_x_043_cell012.1, root088_m3_q4F_x_043_cell012.2, root088_m3_q4F_x_043_cell013.1, root088_m3_q4F_x_043_cell013.2, root088_m3_q4F_x_043_cell014.1, root088_m3_q4F_x_043_cell014.2, root088_m3_q4F_x_043_cell015.1, root088_m3_q4F_x_043_cell015.2, root088_m3_q4F_x_043_cell016.1, root088_m3_q4F_x_043_cell016.2, root088_m3_q4F_x_043_cell017.1, root088_m3_q4F_x_043_cell017.2, root088_m3_q4F_x_043_cell018.1, root088_m3_q4F_x_043_cell018.2, root088_m3_q4F_x_043_cell019.1, root088_m3_q4F_x_043_cell019.2, root088_m3_q4F_x_043_cell020.1, root088_m3_q4F_x_043_cell020.2, root088_m3_q4F_x_043_cell021.1, root088_m3_q4F_x_043_cell021.2, root088_m3_q4F_x_043_cell022.1, root088_m3_q4F_x_043_cell022.2, root088_m3_q4F_x_043_cell023.1, root088_m3_q4F_x_043_cell023.2, root088_m3_q4F_x_043_cell024.1, root088_m3_q4F_x_043_cell024.2, root088_m3_q4F_x_043_cell025.1, root088_m3_q4F_x_043_cell025.2, Bool.true_and]

/-- Breakpoints of cells 1144..1169 of piece `x` (q = 4). -/
def q4F_x_044_b : List QF := [
  (102151, 102400), (2043269, 2048000), (1021759, 1024000), (2043767, 2048000),
  (127751, 128000), (408853, 409600), (4088779, 4096000), (1022257, 1024000),
  (4089277, 4096000), (2044763, 2048000), (163591, 163840), (511253, 512000),
  (4090273, 4096000), (2045261, 2048000), (4090771, 4096000), (204551, 204800),
  (4091269, 4096000), (2045759, 2048000), (255751, 256000), (2046257, 2048000),
  (1023253, 1024000), (4093261, 4096000), (409351, 409600), (4093759, 4096000),
  (511751, 512000), (4094257, 4096000), (2047253, 2048000)]

private theorem root088_m3_q4F_x_044_cell000 :
    qlt (102151, 102400) (2043269, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (102151, 102400) (2043269, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell001 :
    qlt (2043269, 2048000) (1021759, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2043269, 2048000) (1021759, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell002 :
    qlt (1021759, 1024000) (2043767, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1021759, 1024000) (2043767, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell003 :
    qlt (2043767, 2048000) (127751, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2043767, 2048000) (127751, 128000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell004 :
    qlt (127751, 128000) (408853, 409600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (127751, 128000) (408853, 409600)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell005 :
    qlt (408853, 409600) (4088779, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (408853, 409600) (4088779, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell006 :
    qlt (4088779, 4096000) (1022257, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4088779, 4096000) (1022257, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell007 :
    qlt (1022257, 1024000) (4089277, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1022257, 1024000) (4089277, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell008 :
    qlt (4089277, 4096000) (2044763, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4089277, 4096000) (2044763, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell009 :
    qlt (2044763, 2048000) (163591, 163840) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2044763, 2048000) (163591, 163840)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell010 :
    qlt (163591, 163840) (511253, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (163591, 163840) (511253, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell011 :
    qlt (511253, 512000) (4090273, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (511253, 512000) (4090273, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell012 :
    qlt (4090273, 4096000) (2045261, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4090273, 4096000) (2045261, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell013 :
    qlt (2045261, 2048000) (4090771, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2045261, 2048000) (4090771, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell014 :
    qlt (4090771, 4096000) (204551, 204800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4090771, 4096000) (204551, 204800)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell015 :
    qlt (204551, 204800) (4091269, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (204551, 204800) (4091269, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell016 :
    qlt (4091269, 4096000) (2045759, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4091269, 4096000) (2045759, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell017 :
    qlt (2045759, 2048000) (255751, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2045759, 2048000) (255751, 256000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell018 :
    qlt (255751, 256000) (2046257, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (255751, 256000) (2046257, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell019 :
    qlt (2046257, 2048000) (1023253, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2046257, 2048000) (1023253, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell020 :
    qlt (1023253, 1024000) (4093261, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1023253, 1024000) (4093261, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell021 :
    qlt (4093261, 4096000) (409351, 409600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4093261, 4096000) (409351, 409600)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell022 :
    qlt (409351, 409600) (4093759, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (409351, 409600) (4093759, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell023 :
    qlt (4093759, 4096000) (511751, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4093759, 4096000) (511751, 512000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell024 :
    qlt (511751, 512000) (4094257, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (511751, 512000) (4094257, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_044_cell025 :
    qlt (4094257, 4096000) (2047253, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4094257, 4096000) (2047253, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q4F_x_044 :
    cellsOK (fieldUB q4D 4 vLogRF .x) (kxQ 4) q4F_x_044_b = true := by
  simp only [q4F_x_044_b, cellsOK, root088_m3_q4F_x_044_cell000.1, root088_m3_q4F_x_044_cell000.2, root088_m3_q4F_x_044_cell001.1, root088_m3_q4F_x_044_cell001.2, root088_m3_q4F_x_044_cell002.1, root088_m3_q4F_x_044_cell002.2, root088_m3_q4F_x_044_cell003.1, root088_m3_q4F_x_044_cell003.2, root088_m3_q4F_x_044_cell004.1, root088_m3_q4F_x_044_cell004.2, root088_m3_q4F_x_044_cell005.1, root088_m3_q4F_x_044_cell005.2, root088_m3_q4F_x_044_cell006.1, root088_m3_q4F_x_044_cell006.2, root088_m3_q4F_x_044_cell007.1, root088_m3_q4F_x_044_cell007.2, root088_m3_q4F_x_044_cell008.1, root088_m3_q4F_x_044_cell008.2, root088_m3_q4F_x_044_cell009.1, root088_m3_q4F_x_044_cell009.2, root088_m3_q4F_x_044_cell010.1, root088_m3_q4F_x_044_cell010.2, root088_m3_q4F_x_044_cell011.1, root088_m3_q4F_x_044_cell011.2, root088_m3_q4F_x_044_cell012.1, root088_m3_q4F_x_044_cell012.2, root088_m3_q4F_x_044_cell013.1, root088_m3_q4F_x_044_cell013.2, root088_m3_q4F_x_044_cell014.1, root088_m3_q4F_x_044_cell014.2, root088_m3_q4F_x_044_cell015.1, root088_m3_q4F_x_044_cell015.2, root088_m3_q4F_x_044_cell016.1, root088_m3_q4F_x_044_cell016.2, root088_m3_q4F_x_044_cell017.1, root088_m3_q4F_x_044_cell017.2, root088_m3_q4F_x_044_cell018.1, root088_m3_q4F_x_044_cell018.2, root088_m3_q4F_x_044_cell019.1, root088_m3_q4F_x_044_cell019.2, root088_m3_q4F_x_044_cell020.1, root088_m3_q4F_x_044_cell020.2, root088_m3_q4F_x_044_cell021.1, root088_m3_q4F_x_044_cell021.2, root088_m3_q4F_x_044_cell022.1, root088_m3_q4F_x_044_cell022.2, root088_m3_q4F_x_044_cell023.1, root088_m3_q4F_x_044_cell023.2, root088_m3_q4F_x_044_cell024.1, root088_m3_q4F_x_044_cell024.2, root088_m3_q4F_x_044_cell025.1, root088_m3_q4F_x_044_cell025.2, Bool.true_and]

/-- Breakpoints of cells 1170..1177 of piece `x` (q = 4). -/
def q4F_x_045_b : List QF := [
  (2047253, 2048000), (818951, 819200), (1023751, 1024000), (4095253, 4096000),
  (2047751, 2048000), (8191253, 8192000), (4095751, 4096000), (8191751, 8192000),
  (1, 1)]

private theorem root088_m3_q4F_x_045_cell000 :
    qlt (2047253, 2048000) (818951, 819200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2047253, 2048000) (818951, 819200)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell001 :
    qlt (818951, 819200) (1023751, 1024000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (818951, 819200) (1023751, 1024000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell002 :
    qlt (1023751, 1024000) (4095253, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (1023751, 1024000) (4095253, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell003 :
    qlt (4095253, 4096000) (2047751, 2048000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4095253, 4096000) (2047751, 2048000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell004 :
    qlt (2047751, 2048000) (8191253, 8192000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (2047751, 2048000) (8191253, 8192000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell005 :
    qlt (8191253, 8192000) (4095751, 4096000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (8191253, 8192000) (4095751, 4096000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell006 :
    qlt (4095751, 4096000) (8191751, 8192000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (4095751, 4096000) (8191751, 8192000)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_x_045_cell007 :
    qlt (8191751, 8192000) (1, 1) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .x) (8191751, 8192000) (1, 1)) (kxQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 8 cells, about 736 transcendental evaluations (field mode). -/
theorem q4F_x_045 :
    cellsOK (fieldUB q4D 4 vLogRF .x) (kxQ 4) q4F_x_045_b = true := by
  simp only [q4F_x_045_b, cellsOK, root088_m3_q4F_x_045_cell000.1, root088_m3_q4F_x_045_cell000.2, root088_m3_q4F_x_045_cell001.1, root088_m3_q4F_x_045_cell001.2, root088_m3_q4F_x_045_cell002.1, root088_m3_q4F_x_045_cell002.2, root088_m3_q4F_x_045_cell003.1, root088_m3_q4F_x_045_cell003.2, root088_m3_q4F_x_045_cell004.1, root088_m3_q4F_x_045_cell004.2, root088_m3_q4F_x_045_cell005.1, root088_m3_q4F_x_045_cell005.2, root088_m3_q4F_x_045_cell006.1, root088_m3_q4F_x_045_cell006.2, root088_m3_q4F_x_045_cell007.1, root088_m3_q4F_x_045_cell007.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
