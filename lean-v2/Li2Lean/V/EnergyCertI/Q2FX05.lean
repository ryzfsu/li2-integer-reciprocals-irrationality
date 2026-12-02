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

public import Li2Lean.V.EnergyCertI.Q2Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 750..774 of piece `x` (q = 2). -/
def q2F_x_030_b : List QF := [
  (10061, 12800), (201469, 256000), (100859, 128000), (201967, 256000),
  (25277, 32000), (40493, 51200), (101357, 128000), (202963, 256000),
  (50803, 64000), (203461, 256000), (20371, 25600), (203959, 256000),
  (12763, 16000), (204457, 256000), (102353, 128000), (40991, 51200),
  (51301, 64000), (205453, 256000), (102851, 128000), (205951, 256000),
  (1031, 1280), (206449, 256000), (103349, 128000), (206947, 256000),
  (51799, 64000), (41489, 51200)]

private theorem root088_m3_q2F_x_030_cell000 :
    qlt (10061, 12800) (201469, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10061, 12800) (201469, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell001 :
    qlt (201469, 256000) (100859, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (201469, 256000) (100859, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell002 :
    qlt (100859, 128000) (201967, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (100859, 128000) (201967, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell003 :
    qlt (201967, 256000) (25277, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (201967, 256000) (25277, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell004 :
    qlt (25277, 32000) (40493, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (25277, 32000) (40493, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell005 :
    qlt (40493, 51200) (101357, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (40493, 51200) (101357, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell006 :
    qlt (101357, 128000) (202963, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (101357, 128000) (202963, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell007 :
    qlt (202963, 256000) (50803, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (202963, 256000) (50803, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell008 :
    qlt (50803, 64000) (203461, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (50803, 64000) (203461, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell009 :
    qlt (203461, 256000) (20371, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (203461, 256000) (20371, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell010 :
    qlt (20371, 25600) (203959, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20371, 25600) (203959, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell011 :
    qlt (203959, 256000) (12763, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (203959, 256000) (12763, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell012 :
    qlt (12763, 16000) (204457, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12763, 16000) (204457, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell013 :
    qlt (204457, 256000) (102353, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (204457, 256000) (102353, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell014 :
    qlt (102353, 128000) (40991, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (102353, 128000) (40991, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell015 :
    qlt (40991, 51200) (51301, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (40991, 51200) (51301, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell016 :
    qlt (51301, 64000) (205453, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (51301, 64000) (205453, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell017 :
    qlt (205453, 256000) (102851, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (205453, 256000) (102851, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell018 :
    qlt (102851, 128000) (205951, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (102851, 128000) (205951, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell019 :
    qlt (205951, 256000) (1031, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (205951, 256000) (1031, 1280)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell020 :
    qlt (1031, 1280) (206449, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1031, 1280) (206449, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell021 :
    qlt (206449, 256000) (103349, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (206449, 256000) (103349, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell022 :
    qlt (103349, 128000) (206947, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (103349, 128000) (206947, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell023 :
    qlt (206947, 256000) (51799, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (206947, 256000) (51799, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_030_cell024 :
    qlt (51799, 64000) (41489, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (51799, 64000) (41489, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_030 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_030_b = true := by
  simp only [q2F_x_030_b, cellsOK, root088_m3_q2F_x_030_cell000.1, root088_m3_q2F_x_030_cell000.2, root088_m3_q2F_x_030_cell001.1, root088_m3_q2F_x_030_cell001.2, root088_m3_q2F_x_030_cell002.1, root088_m3_q2F_x_030_cell002.2, root088_m3_q2F_x_030_cell003.1, root088_m3_q2F_x_030_cell003.2, root088_m3_q2F_x_030_cell004.1, root088_m3_q2F_x_030_cell004.2, root088_m3_q2F_x_030_cell005.1, root088_m3_q2F_x_030_cell005.2, root088_m3_q2F_x_030_cell006.1, root088_m3_q2F_x_030_cell006.2, root088_m3_q2F_x_030_cell007.1, root088_m3_q2F_x_030_cell007.2, root088_m3_q2F_x_030_cell008.1, root088_m3_q2F_x_030_cell008.2, root088_m3_q2F_x_030_cell009.1, root088_m3_q2F_x_030_cell009.2, root088_m3_q2F_x_030_cell010.1, root088_m3_q2F_x_030_cell010.2, root088_m3_q2F_x_030_cell011.1, root088_m3_q2F_x_030_cell011.2, root088_m3_q2F_x_030_cell012.1, root088_m3_q2F_x_030_cell012.2, root088_m3_q2F_x_030_cell013.1, root088_m3_q2F_x_030_cell013.2, root088_m3_q2F_x_030_cell014.1, root088_m3_q2F_x_030_cell014.2, root088_m3_q2F_x_030_cell015.1, root088_m3_q2F_x_030_cell015.2, root088_m3_q2F_x_030_cell016.1, root088_m3_q2F_x_030_cell016.2, root088_m3_q2F_x_030_cell017.1, root088_m3_q2F_x_030_cell017.2, root088_m3_q2F_x_030_cell018.1, root088_m3_q2F_x_030_cell018.2, root088_m3_q2F_x_030_cell019.1, root088_m3_q2F_x_030_cell019.2, root088_m3_q2F_x_030_cell020.1, root088_m3_q2F_x_030_cell020.2, root088_m3_q2F_x_030_cell021.1, root088_m3_q2F_x_030_cell021.2, root088_m3_q2F_x_030_cell022.1, root088_m3_q2F_x_030_cell022.2, root088_m3_q2F_x_030_cell023.1, root088_m3_q2F_x_030_cell023.2, root088_m3_q2F_x_030_cell024.1, root088_m3_q2F_x_030_cell024.2, Bool.true_and]

/-- Breakpoints of cells 775..799 of piece `x` (q = 2). -/
def q2F_x_031_b : List QF := [
  (41489, 51200), (103847, 128000), (207943, 256000), (3253, 4000),
  (208441, 256000), (20869, 25600), (208939, 256000), (52297, 64000),
  (209437, 256000), (104843, 128000), (41987, 51200), (26273, 32000),
  (210433, 256000), (105341, 128000), (210931, 256000), (10559, 12800),
  (211429, 256000), (105839, 128000), (211927, 256000), (13261, 16000),
  (8497, 10240), (106337, 128000), (212923, 256000), (53293, 64000),
  (213421, 256000), (21367, 25600)]

private theorem root088_m3_q2F_x_031_cell000 :
    qlt (41489, 51200) (103847, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41489, 51200) (103847, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell001 :
    qlt (103847, 128000) (207943, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (103847, 128000) (207943, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell002 :
    qlt (207943, 256000) (3253, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (207943, 256000) (3253, 4000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell003 :
    qlt (3253, 4000) (208441, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3253, 4000) (208441, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell004 :
    qlt (208441, 256000) (20869, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (208441, 256000) (20869, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell005 :
    qlt (20869, 25600) (208939, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20869, 25600) (208939, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell006 :
    qlt (208939, 256000) (52297, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (208939, 256000) (52297, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell007 :
    qlt (52297, 64000) (209437, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (52297, 64000) (209437, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell008 :
    qlt (209437, 256000) (104843, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (209437, 256000) (104843, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell009 :
    qlt (104843, 128000) (41987, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (104843, 128000) (41987, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell010 :
    qlt (41987, 51200) (26273, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41987, 51200) (26273, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell011 :
    qlt (26273, 32000) (210433, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26273, 32000) (210433, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell012 :
    qlt (210433, 256000) (105341, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (210433, 256000) (105341, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell013 :
    qlt (105341, 128000) (210931, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (105341, 128000) (210931, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell014 :
    qlt (210931, 256000) (10559, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (210931, 256000) (10559, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell015 :
    qlt (10559, 12800) (211429, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10559, 12800) (211429, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell016 :
    qlt (211429, 256000) (105839, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (211429, 256000) (105839, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell017 :
    qlt (105839, 128000) (211927, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (105839, 128000) (211927, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell018 :
    qlt (211927, 256000) (13261, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (211927, 256000) (13261, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell019 :
    qlt (13261, 16000) (8497, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13261, 16000) (8497, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell020 :
    qlt (8497, 10240) (106337, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8497, 10240) (106337, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell021 :
    qlt (106337, 128000) (212923, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (106337, 128000) (212923, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell022 :
    qlt (212923, 256000) (53293, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (212923, 256000) (53293, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell023 :
    qlt (53293, 64000) (213421, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (53293, 64000) (213421, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_031_cell024 :
    qlt (213421, 256000) (21367, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (213421, 256000) (21367, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_031 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_031_b = true := by
  simp only [q2F_x_031_b, cellsOK, root088_m3_q2F_x_031_cell000.1, root088_m3_q2F_x_031_cell000.2, root088_m3_q2F_x_031_cell001.1, root088_m3_q2F_x_031_cell001.2, root088_m3_q2F_x_031_cell002.1, root088_m3_q2F_x_031_cell002.2, root088_m3_q2F_x_031_cell003.1, root088_m3_q2F_x_031_cell003.2, root088_m3_q2F_x_031_cell004.1, root088_m3_q2F_x_031_cell004.2, root088_m3_q2F_x_031_cell005.1, root088_m3_q2F_x_031_cell005.2, root088_m3_q2F_x_031_cell006.1, root088_m3_q2F_x_031_cell006.2, root088_m3_q2F_x_031_cell007.1, root088_m3_q2F_x_031_cell007.2, root088_m3_q2F_x_031_cell008.1, root088_m3_q2F_x_031_cell008.2, root088_m3_q2F_x_031_cell009.1, root088_m3_q2F_x_031_cell009.2, root088_m3_q2F_x_031_cell010.1, root088_m3_q2F_x_031_cell010.2, root088_m3_q2F_x_031_cell011.1, root088_m3_q2F_x_031_cell011.2, root088_m3_q2F_x_031_cell012.1, root088_m3_q2F_x_031_cell012.2, root088_m3_q2F_x_031_cell013.1, root088_m3_q2F_x_031_cell013.2, root088_m3_q2F_x_031_cell014.1, root088_m3_q2F_x_031_cell014.2, root088_m3_q2F_x_031_cell015.1, root088_m3_q2F_x_031_cell015.2, root088_m3_q2F_x_031_cell016.1, root088_m3_q2F_x_031_cell016.2, root088_m3_q2F_x_031_cell017.1, root088_m3_q2F_x_031_cell017.2, root088_m3_q2F_x_031_cell018.1, root088_m3_q2F_x_031_cell018.2, root088_m3_q2F_x_031_cell019.1, root088_m3_q2F_x_031_cell019.2, root088_m3_q2F_x_031_cell020.1, root088_m3_q2F_x_031_cell020.2, root088_m3_q2F_x_031_cell021.1, root088_m3_q2F_x_031_cell021.2, root088_m3_q2F_x_031_cell022.1, root088_m3_q2F_x_031_cell022.2, root088_m3_q2F_x_031_cell023.1, root088_m3_q2F_x_031_cell023.2, root088_m3_q2F_x_031_cell024.1, root088_m3_q2F_x_031_cell024.2, Bool.true_and]

/-- Breakpoints of cells 800..824 of piece `x` (q = 2). -/
def q2F_x_032_b : List QF := [
  (21367, 25600), (213919, 256000), (26771, 32000), (214417, 256000),
  (107333, 128000), (42983, 51200), (53791, 64000), (215413, 256000),
  (107831, 128000), (215911, 256000), (1351, 1600), (432569, 512000),
  (216409, 256000), (433067, 512000), (108329, 128000), (86713, 102400),
  (216907, 256000), (434063, 512000), (54289, 64000), (434561, 512000),
  (43481, 51200), (435059, 512000), (108827, 128000), (435557, 512000),
  (217903, 256000), (87211, 102400)]

private theorem root088_m3_q2F_x_032_cell000 :
    qlt (21367, 25600) (213919, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21367, 25600) (213919, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell001 :
    qlt (213919, 256000) (26771, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (213919, 256000) (26771, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell002 :
    qlt (26771, 32000) (214417, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26771, 32000) (214417, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell003 :
    qlt (214417, 256000) (107333, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (214417, 256000) (107333, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell004 :
    qlt (107333, 128000) (42983, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (107333, 128000) (42983, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell005 :
    qlt (42983, 51200) (53791, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (42983, 51200) (53791, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell006 :
    qlt (53791, 64000) (215413, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (53791, 64000) (215413, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell007 :
    qlt (215413, 256000) (107831, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (215413, 256000) (107831, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell008 :
    qlt (107831, 128000) (215911, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (107831, 128000) (215911, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell009 :
    qlt (215911, 256000) (1351, 1600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (215911, 256000) (1351, 1600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell010 :
    qlt (1351, 1600) (432569, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1351, 1600) (432569, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell011 :
    qlt (432569, 512000) (216409, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (432569, 512000) (216409, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell012 :
    qlt (216409, 256000) (433067, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (216409, 256000) (433067, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell013 :
    qlt (433067, 512000) (108329, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (433067, 512000) (108329, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell014 :
    qlt (108329, 128000) (86713, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (108329, 128000) (86713, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell015 :
    qlt (86713, 102400) (216907, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (86713, 102400) (216907, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell016 :
    qlt (216907, 256000) (434063, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (216907, 256000) (434063, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell017 :
    qlt (434063, 512000) (54289, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (434063, 512000) (54289, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell018 :
    qlt (54289, 64000) (434561, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (54289, 64000) (434561, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell019 :
    qlt (434561, 512000) (43481, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (434561, 512000) (43481, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell020 :
    qlt (43481, 51200) (435059, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (43481, 51200) (435059, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell021 :
    qlt (435059, 512000) (108827, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (435059, 512000) (108827, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell022 :
    qlt (108827, 128000) (435557, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (108827, 128000) (435557, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell023 :
    qlt (435557, 512000) (217903, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (435557, 512000) (217903, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_032_cell024 :
    qlt (217903, 256000) (87211, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (217903, 256000) (87211, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_032 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_032_b = true := by
  simp only [q2F_x_032_b, cellsOK, root088_m3_q2F_x_032_cell000.1, root088_m3_q2F_x_032_cell000.2, root088_m3_q2F_x_032_cell001.1, root088_m3_q2F_x_032_cell001.2, root088_m3_q2F_x_032_cell002.1, root088_m3_q2F_x_032_cell002.2, root088_m3_q2F_x_032_cell003.1, root088_m3_q2F_x_032_cell003.2, root088_m3_q2F_x_032_cell004.1, root088_m3_q2F_x_032_cell004.2, root088_m3_q2F_x_032_cell005.1, root088_m3_q2F_x_032_cell005.2, root088_m3_q2F_x_032_cell006.1, root088_m3_q2F_x_032_cell006.2, root088_m3_q2F_x_032_cell007.1, root088_m3_q2F_x_032_cell007.2, root088_m3_q2F_x_032_cell008.1, root088_m3_q2F_x_032_cell008.2, root088_m3_q2F_x_032_cell009.1, root088_m3_q2F_x_032_cell009.2, root088_m3_q2F_x_032_cell010.1, root088_m3_q2F_x_032_cell010.2, root088_m3_q2F_x_032_cell011.1, root088_m3_q2F_x_032_cell011.2, root088_m3_q2F_x_032_cell012.1, root088_m3_q2F_x_032_cell012.2, root088_m3_q2F_x_032_cell013.1, root088_m3_q2F_x_032_cell013.2, root088_m3_q2F_x_032_cell014.1, root088_m3_q2F_x_032_cell014.2, root088_m3_q2F_x_032_cell015.1, root088_m3_q2F_x_032_cell015.2, root088_m3_q2F_x_032_cell016.1, root088_m3_q2F_x_032_cell016.2, root088_m3_q2F_x_032_cell017.1, root088_m3_q2F_x_032_cell017.2, root088_m3_q2F_x_032_cell018.1, root088_m3_q2F_x_032_cell018.2, root088_m3_q2F_x_032_cell019.1, root088_m3_q2F_x_032_cell019.2, root088_m3_q2F_x_032_cell020.1, root088_m3_q2F_x_032_cell020.2, root088_m3_q2F_x_032_cell021.1, root088_m3_q2F_x_032_cell021.2, root088_m3_q2F_x_032_cell022.1, root088_m3_q2F_x_032_cell022.2, root088_m3_q2F_x_032_cell023.1, root088_m3_q2F_x_032_cell023.2, root088_m3_q2F_x_032_cell024.1, root088_m3_q2F_x_032_cell024.2, Bool.true_and]

/-- Breakpoints of cells 825..849 of piece `x` (q = 2). -/
def q2F_x_033_b : List QF := [
  (87211, 102400), (27269, 32000), (436553, 512000), (218401, 256000),
  (437051, 512000), (4373, 5120), (218899, 256000), (54787, 64000),
  (219397, 256000), (109823, 128000), (43979, 51200), (13759, 16000),
  (220393, 256000), (88207, 102400), (110321, 128000), (441533, 512000),
  (220891, 256000), (442031, 512000), (11057, 12800), (442529, 512000),
  (221389, 256000), (443027, 512000), (110819, 128000), (17741, 20480),
  (221887, 256000), (444023, 512000)]

private theorem root088_m3_q2F_x_033_cell000 :
    qlt (87211, 102400) (27269, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (87211, 102400) (27269, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell001 :
    qlt (27269, 32000) (436553, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (27269, 32000) (436553, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell002 :
    qlt (436553, 512000) (218401, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (436553, 512000) (218401, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell003 :
    qlt (218401, 256000) (437051, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (218401, 256000) (437051, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell004 :
    qlt (437051, 512000) (4373, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (437051, 512000) (4373, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell005 :
    qlt (4373, 5120) (218899, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4373, 5120) (218899, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell006 :
    qlt (218899, 256000) (54787, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (218899, 256000) (54787, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell007 :
    qlt (54787, 64000) (219397, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (54787, 64000) (219397, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell008 :
    qlt (219397, 256000) (109823, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (219397, 256000) (109823, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell009 :
    qlt (109823, 128000) (43979, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (109823, 128000) (43979, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell010 :
    qlt (43979, 51200) (13759, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (43979, 51200) (13759, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell011 :
    qlt (13759, 16000) (220393, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13759, 16000) (220393, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell012 :
    qlt (220393, 256000) (88207, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (220393, 256000) (88207, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell013 :
    qlt (88207, 102400) (110321, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (88207, 102400) (110321, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell014 :
    qlt (110321, 128000) (441533, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (110321, 128000) (441533, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell015 :
    qlt (441533, 512000) (220891, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (441533, 512000) (220891, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell016 :
    qlt (220891, 256000) (442031, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (220891, 256000) (442031, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell017 :
    qlt (442031, 512000) (11057, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (442031, 512000) (11057, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell018 :
    qlt (11057, 12800) (442529, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11057, 12800) (442529, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell019 :
    qlt (442529, 512000) (221389, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (442529, 512000) (221389, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell020 :
    qlt (221389, 256000) (443027, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (221389, 256000) (443027, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell021 :
    qlt (443027, 512000) (110819, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (443027, 512000) (110819, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell022 :
    qlt (110819, 128000) (17741, 20480) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (110819, 128000) (17741, 20480)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell023 :
    qlt (17741, 20480) (221887, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17741, 20480) (221887, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_033_cell024 :
    qlt (221887, 256000) (444023, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (221887, 256000) (444023, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_033 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_033_b = true := by
  simp only [q2F_x_033_b, cellsOK, root088_m3_q2F_x_033_cell000.1, root088_m3_q2F_x_033_cell000.2, root088_m3_q2F_x_033_cell001.1, root088_m3_q2F_x_033_cell001.2, root088_m3_q2F_x_033_cell002.1, root088_m3_q2F_x_033_cell002.2, root088_m3_q2F_x_033_cell003.1, root088_m3_q2F_x_033_cell003.2, root088_m3_q2F_x_033_cell004.1, root088_m3_q2F_x_033_cell004.2, root088_m3_q2F_x_033_cell005.1, root088_m3_q2F_x_033_cell005.2, root088_m3_q2F_x_033_cell006.1, root088_m3_q2F_x_033_cell006.2, root088_m3_q2F_x_033_cell007.1, root088_m3_q2F_x_033_cell007.2, root088_m3_q2F_x_033_cell008.1, root088_m3_q2F_x_033_cell008.2, root088_m3_q2F_x_033_cell009.1, root088_m3_q2F_x_033_cell009.2, root088_m3_q2F_x_033_cell010.1, root088_m3_q2F_x_033_cell010.2, root088_m3_q2F_x_033_cell011.1, root088_m3_q2F_x_033_cell011.2, root088_m3_q2F_x_033_cell012.1, root088_m3_q2F_x_033_cell012.2, root088_m3_q2F_x_033_cell013.1, root088_m3_q2F_x_033_cell013.2, root088_m3_q2F_x_033_cell014.1, root088_m3_q2F_x_033_cell014.2, root088_m3_q2F_x_033_cell015.1, root088_m3_q2F_x_033_cell015.2, root088_m3_q2F_x_033_cell016.1, root088_m3_q2F_x_033_cell016.2, root088_m3_q2F_x_033_cell017.1, root088_m3_q2F_x_033_cell017.2, root088_m3_q2F_x_033_cell018.1, root088_m3_q2F_x_033_cell018.2, root088_m3_q2F_x_033_cell019.1, root088_m3_q2F_x_033_cell019.2, root088_m3_q2F_x_033_cell020.1, root088_m3_q2F_x_033_cell020.2, root088_m3_q2F_x_033_cell021.1, root088_m3_q2F_x_033_cell021.2, root088_m3_q2F_x_033_cell022.1, root088_m3_q2F_x_033_cell022.2, root088_m3_q2F_x_033_cell023.1, root088_m3_q2F_x_033_cell023.2, root088_m3_q2F_x_033_cell024.1, root088_m3_q2F_x_033_cell024.2, Bool.true_and]

/-- Breakpoints of cells 850..874 of piece `x` (q = 2). -/
def q2F_x_034_b : List QF := [
  (444023, 512000), (27767, 32000), (444521, 512000), (44477, 51200),
  (445019, 512000), (111317, 128000), (445517, 512000), (222883, 256000),
  (89203, 102400), (55783, 64000), (446513, 512000), (223381, 256000),
  (447011, 512000), (22363, 25600), (447509, 512000), (223879, 256000),
  (448007, 512000), (1751, 2000), (89701, 102400), (224377, 256000),
  (449003, 512000), (112313, 128000), (449501, 512000), (1799, 2048),
  (449999, 512000), (56281, 64000)]

private theorem root088_m3_q2F_x_034_cell000 :
    qlt (444023, 512000) (27767, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (444023, 512000) (27767, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell001 :
    qlt (27767, 32000) (444521, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (27767, 32000) (444521, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell002 :
    qlt (444521, 512000) (44477, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (444521, 512000) (44477, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell003 :
    qlt (44477, 51200) (445019, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (44477, 51200) (445019, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell004 :
    qlt (445019, 512000) (111317, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (445019, 512000) (111317, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell005 :
    qlt (111317, 128000) (445517, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (111317, 128000) (445517, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell006 :
    qlt (445517, 512000) (222883, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (445517, 512000) (222883, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell007 :
    qlt (222883, 256000) (89203, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (222883, 256000) (89203, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell008 :
    qlt (89203, 102400) (55783, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (89203, 102400) (55783, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell009 :
    qlt (55783, 64000) (446513, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (55783, 64000) (446513, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell010 :
    qlt (446513, 512000) (223381, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (446513, 512000) (223381, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell011 :
    qlt (223381, 256000) (447011, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (223381, 256000) (447011, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell012 :
    qlt (447011, 512000) (22363, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (447011, 512000) (22363, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell013 :
    qlt (22363, 25600) (447509, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22363, 25600) (447509, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell014 :
    qlt (447509, 512000) (223879, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (447509, 512000) (223879, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell015 :
    qlt (223879, 256000) (448007, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (223879, 256000) (448007, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell016 :
    qlt (448007, 512000) (1751, 2000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (448007, 512000) (1751, 2000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell017 :
    qlt (1751, 2000) (89701, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1751, 2000) (89701, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell018 :
    qlt (89701, 102400) (224377, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (89701, 102400) (224377, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell019 :
    qlt (224377, 256000) (449003, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (224377, 256000) (449003, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell020 :
    qlt (449003, 512000) (112313, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (449003, 512000) (112313, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell021 :
    qlt (112313, 128000) (449501, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (112313, 128000) (449501, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell022 :
    qlt (449501, 512000) (1799, 2048) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (449501, 512000) (1799, 2048)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell023 :
    qlt (1799, 2048) (449999, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1799, 2048) (449999, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_034_cell024 :
    qlt (449999, 512000) (56281, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (449999, 512000) (56281, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_034 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_034_b = true := by
  simp only [q2F_x_034_b, cellsOK, root088_m3_q2F_x_034_cell000.1, root088_m3_q2F_x_034_cell000.2, root088_m3_q2F_x_034_cell001.1, root088_m3_q2F_x_034_cell001.2, root088_m3_q2F_x_034_cell002.1, root088_m3_q2F_x_034_cell002.2, root088_m3_q2F_x_034_cell003.1, root088_m3_q2F_x_034_cell003.2, root088_m3_q2F_x_034_cell004.1, root088_m3_q2F_x_034_cell004.2, root088_m3_q2F_x_034_cell005.1, root088_m3_q2F_x_034_cell005.2, root088_m3_q2F_x_034_cell006.1, root088_m3_q2F_x_034_cell006.2, root088_m3_q2F_x_034_cell007.1, root088_m3_q2F_x_034_cell007.2, root088_m3_q2F_x_034_cell008.1, root088_m3_q2F_x_034_cell008.2, root088_m3_q2F_x_034_cell009.1, root088_m3_q2F_x_034_cell009.2, root088_m3_q2F_x_034_cell010.1, root088_m3_q2F_x_034_cell010.2, root088_m3_q2F_x_034_cell011.1, root088_m3_q2F_x_034_cell011.2, root088_m3_q2F_x_034_cell012.1, root088_m3_q2F_x_034_cell012.2, root088_m3_q2F_x_034_cell013.1, root088_m3_q2F_x_034_cell013.2, root088_m3_q2F_x_034_cell014.1, root088_m3_q2F_x_034_cell014.2, root088_m3_q2F_x_034_cell015.1, root088_m3_q2F_x_034_cell015.2, root088_m3_q2F_x_034_cell016.1, root088_m3_q2F_x_034_cell016.2, root088_m3_q2F_x_034_cell017.1, root088_m3_q2F_x_034_cell017.2, root088_m3_q2F_x_034_cell018.1, root088_m3_q2F_x_034_cell018.2, root088_m3_q2F_x_034_cell019.1, root088_m3_q2F_x_034_cell019.2, root088_m3_q2F_x_034_cell020.1, root088_m3_q2F_x_034_cell020.2, root088_m3_q2F_x_034_cell021.1, root088_m3_q2F_x_034_cell021.2, root088_m3_q2F_x_034_cell022.1, root088_m3_q2F_x_034_cell022.2, root088_m3_q2F_x_034_cell023.1, root088_m3_q2F_x_034_cell023.2, root088_m3_q2F_x_034_cell024.1, root088_m3_q2F_x_034_cell024.2, Bool.true_and]

/-- Breakpoints of cells 875..899 of piece `x` (q = 2). -/
def q2F_x_035_b : List QF := [
  (56281, 64000), (450497, 512000), (225373, 256000), (90199, 102400),
  (112811, 128000), (451493, 512000), (225871, 256000), (451991, 512000),
  (5653, 6400), (452489, 512000), (226369, 256000), (452987, 512000),
  (113309, 128000), (90697, 102400), (226867, 256000), (453983, 512000),
  (56779, 64000), (454481, 512000), (45473, 51200), (454979, 512000),
  (113807, 128000), (455477, 512000), (227863, 256000), (18239, 20480),
  (14257, 16000), (456473, 512000)]

private theorem root088_m3_q2F_x_035_cell000 :
    qlt (56281, 64000) (450497, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (56281, 64000) (450497, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell001 :
    qlt (450497, 512000) (225373, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (450497, 512000) (225373, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell002 :
    qlt (225373, 256000) (90199, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (225373, 256000) (90199, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell003 :
    qlt (90199, 102400) (112811, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (90199, 102400) (112811, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell004 :
    qlt (112811, 128000) (451493, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (112811, 128000) (451493, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell005 :
    qlt (451493, 512000) (225871, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (451493, 512000) (225871, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell006 :
    qlt (225871, 256000) (451991, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (225871, 256000) (451991, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell007 :
    qlt (451991, 512000) (5653, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (451991, 512000) (5653, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell008 :
    qlt (5653, 6400) (452489, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5653, 6400) (452489, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell009 :
    qlt (452489, 512000) (226369, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (452489, 512000) (226369, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell010 :
    qlt (226369, 256000) (452987, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (226369, 256000) (452987, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell011 :
    qlt (452987, 512000) (113309, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (452987, 512000) (113309, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell012 :
    qlt (113309, 128000) (90697, 102400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (113309, 128000) (90697, 102400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell013 :
    qlt (90697, 102400) (226867, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (90697, 102400) (226867, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell014 :
    qlt (226867, 256000) (453983, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (226867, 256000) (453983, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell015 :
    qlt (453983, 512000) (56779, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (453983, 512000) (56779, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell016 :
    qlt (56779, 64000) (454481, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (56779, 64000) (454481, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell017 :
    qlt (454481, 512000) (45473, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (454481, 512000) (45473, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell018 :
    qlt (45473, 51200) (454979, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (45473, 51200) (454979, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell019 :
    qlt (454979, 512000) (113807, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (454979, 512000) (113807, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell020 :
    qlt (113807, 128000) (455477, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (113807, 128000) (455477, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell021 :
    qlt (455477, 512000) (227863, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (455477, 512000) (227863, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell022 :
    qlt (227863, 256000) (18239, 20480) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (227863, 256000) (18239, 20480)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell023 :
    qlt (18239, 20480) (14257, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18239, 20480) (14257, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_035_cell024 :
    qlt (14257, 16000) (456473, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (14257, 16000) (456473, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_035 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_035_b = true := by
  simp only [q2F_x_035_b, cellsOK, root088_m3_q2F_x_035_cell000.1, root088_m3_q2F_x_035_cell000.2, root088_m3_q2F_x_035_cell001.1, root088_m3_q2F_x_035_cell001.2, root088_m3_q2F_x_035_cell002.1, root088_m3_q2F_x_035_cell002.2, root088_m3_q2F_x_035_cell003.1, root088_m3_q2F_x_035_cell003.2, root088_m3_q2F_x_035_cell004.1, root088_m3_q2F_x_035_cell004.2, root088_m3_q2F_x_035_cell005.1, root088_m3_q2F_x_035_cell005.2, root088_m3_q2F_x_035_cell006.1, root088_m3_q2F_x_035_cell006.2, root088_m3_q2F_x_035_cell007.1, root088_m3_q2F_x_035_cell007.2, root088_m3_q2F_x_035_cell008.1, root088_m3_q2F_x_035_cell008.2, root088_m3_q2F_x_035_cell009.1, root088_m3_q2F_x_035_cell009.2, root088_m3_q2F_x_035_cell010.1, root088_m3_q2F_x_035_cell010.2, root088_m3_q2F_x_035_cell011.1, root088_m3_q2F_x_035_cell011.2, root088_m3_q2F_x_035_cell012.1, root088_m3_q2F_x_035_cell012.2, root088_m3_q2F_x_035_cell013.1, root088_m3_q2F_x_035_cell013.2, root088_m3_q2F_x_035_cell014.1, root088_m3_q2F_x_035_cell014.2, root088_m3_q2F_x_035_cell015.1, root088_m3_q2F_x_035_cell015.2, root088_m3_q2F_x_035_cell016.1, root088_m3_q2F_x_035_cell016.2, root088_m3_q2F_x_035_cell017.1, root088_m3_q2F_x_035_cell017.2, root088_m3_q2F_x_035_cell018.1, root088_m3_q2F_x_035_cell018.2, root088_m3_q2F_x_035_cell019.1, root088_m3_q2F_x_035_cell019.2, root088_m3_q2F_x_035_cell020.1, root088_m3_q2F_x_035_cell020.2, root088_m3_q2F_x_035_cell021.1, root088_m3_q2F_x_035_cell021.2, root088_m3_q2F_x_035_cell022.1, root088_m3_q2F_x_035_cell022.2, root088_m3_q2F_x_035_cell023.1, root088_m3_q2F_x_035_cell023.2, root088_m3_q2F_x_035_cell024.1, root088_m3_q2F_x_035_cell024.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
