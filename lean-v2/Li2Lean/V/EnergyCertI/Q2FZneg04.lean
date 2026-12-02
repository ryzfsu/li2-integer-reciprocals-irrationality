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

/-- Breakpoints of cells 336..347 of piece `zneg` (q = 2). -/
def q2F_zneg_028_b : List QF := [
  (-1783, 1280), (-3559, 2560), (-111, 80), (-709, 512),
  (-1769, 1280), (-3531, 2560), (-881, 640), (-3517, 2560),
  (-351, 256), (-3503, 2560), (-437, 320), (-3489, 2560),
  (-1741, 1280)]

private theorem root088_m3_q2F_zneg_028_cell000 :
    qlt (-1783, 1280) (-3559, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1783, 1280) (-3559, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell001 :
    qlt (-3559, 2560) (-111, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3559, 2560) (-111, 80)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell002 :
    qlt (-111, 80) (-709, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-111, 80) (-709, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell003 :
    qlt (-709, 512) (-1769, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-709, 512) (-1769, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell004 :
    qlt (-1769, 1280) (-3531, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1769, 1280) (-3531, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell005 :
    qlt (-3531, 2560) (-881, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3531, 2560) (-881, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell006 :
    qlt (-881, 640) (-3517, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-881, 640) (-3517, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell007 :
    qlt (-3517, 2560) (-351, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3517, 2560) (-351, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell008 :
    qlt (-351, 256) (-3503, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-351, 256) (-3503, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell009 :
    qlt (-3503, 2560) (-437, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3503, 2560) (-437, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell010 :
    qlt (-437, 320) (-3489, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-437, 320) (-3489, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_028_cell011 :
    qlt (-3489, 2560) (-1741, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3489, 2560) (-1741, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_028 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_028_b = true := by
  simp only [q2F_zneg_028_b, cellsOK, root088_m3_q2F_zneg_028_cell000.1, root088_m3_q2F_zneg_028_cell000.2, root088_m3_q2F_zneg_028_cell001.1, root088_m3_q2F_zneg_028_cell001.2, root088_m3_q2F_zneg_028_cell002.1, root088_m3_q2F_zneg_028_cell002.2, root088_m3_q2F_zneg_028_cell003.1, root088_m3_q2F_zneg_028_cell003.2, root088_m3_q2F_zneg_028_cell004.1, root088_m3_q2F_zneg_028_cell004.2, root088_m3_q2F_zneg_028_cell005.1, root088_m3_q2F_zneg_028_cell005.2, root088_m3_q2F_zneg_028_cell006.1, root088_m3_q2F_zneg_028_cell006.2, root088_m3_q2F_zneg_028_cell007.1, root088_m3_q2F_zneg_028_cell007.2, root088_m3_q2F_zneg_028_cell008.1, root088_m3_q2F_zneg_028_cell008.2, root088_m3_q2F_zneg_028_cell009.1, root088_m3_q2F_zneg_028_cell009.2, root088_m3_q2F_zneg_028_cell010.1, root088_m3_q2F_zneg_028_cell010.2, root088_m3_q2F_zneg_028_cell011.1, root088_m3_q2F_zneg_028_cell011.2, Bool.true_and]

/-- Breakpoints of cells 348..359 of piece `zneg` (q = 2). -/
def q2F_zneg_029_b : List QF := [
  (-1741, 1280), (-695, 512), (-867, 640), (-3461, 2560),
  (-1727, 1280), (-3447, 2560), (-43, 32), (-3433, 2560),
  (-1713, 1280), (-3419, 2560), (-853, 640), (-681, 512),
  (-1699, 1280)]

private theorem root088_m3_q2F_zneg_029_cell000 :
    qlt (-1741, 1280) (-695, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1741, 1280) (-695, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell001 :
    qlt (-695, 512) (-867, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-695, 512) (-867, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell002 :
    qlt (-867, 640) (-3461, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-867, 640) (-3461, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell003 :
    qlt (-3461, 2560) (-1727, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3461, 2560) (-1727, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell004 :
    qlt (-1727, 1280) (-3447, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1727, 1280) (-3447, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell005 :
    qlt (-3447, 2560) (-43, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3447, 2560) (-43, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell006 :
    qlt (-43, 32) (-3433, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-43, 32) (-3433, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell007 :
    qlt (-3433, 2560) (-1713, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3433, 2560) (-1713, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell008 :
    qlt (-1713, 1280) (-3419, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1713, 1280) (-3419, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell009 :
    qlt (-3419, 2560) (-853, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3419, 2560) (-853, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell010 :
    qlt (-853, 640) (-681, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-853, 640) (-681, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_029_cell011 :
    qlt (-681, 512) (-1699, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-681, 512) (-1699, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_029 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_029_b = true := by
  simp only [q2F_zneg_029_b, cellsOK, root088_m3_q2F_zneg_029_cell000.1, root088_m3_q2F_zneg_029_cell000.2, root088_m3_q2F_zneg_029_cell001.1, root088_m3_q2F_zneg_029_cell001.2, root088_m3_q2F_zneg_029_cell002.1, root088_m3_q2F_zneg_029_cell002.2, root088_m3_q2F_zneg_029_cell003.1, root088_m3_q2F_zneg_029_cell003.2, root088_m3_q2F_zneg_029_cell004.1, root088_m3_q2F_zneg_029_cell004.2, root088_m3_q2F_zneg_029_cell005.1, root088_m3_q2F_zneg_029_cell005.2, root088_m3_q2F_zneg_029_cell006.1, root088_m3_q2F_zneg_029_cell006.2, root088_m3_q2F_zneg_029_cell007.1, root088_m3_q2F_zneg_029_cell007.2, root088_m3_q2F_zneg_029_cell008.1, root088_m3_q2F_zneg_029_cell008.2, root088_m3_q2F_zneg_029_cell009.1, root088_m3_q2F_zneg_029_cell009.2, root088_m3_q2F_zneg_029_cell010.1, root088_m3_q2F_zneg_029_cell010.2, root088_m3_q2F_zneg_029_cell011.1, root088_m3_q2F_zneg_029_cell011.2, Bool.true_and]

/-- Breakpoints of cells 360..371 of piece `zneg` (q = 2). -/
def q2F_zneg_030_b : List QF := [
  (-1699, 1280), (-3391, 2560), (-423, 320), (-3377, 2560),
  (-337, 256), (-3363, 2560), (-839, 640), (-3349, 2560),
  (-1671, 1280), (-667, 512), (-13, 10), (-3321, 2560),
  (-1657, 1280)]

private theorem root088_m3_q2F_zneg_030_cell000 :
    qlt (-1699, 1280) (-3391, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1699, 1280) (-3391, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell001 :
    qlt (-3391, 2560) (-423, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3391, 2560) (-423, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell002 :
    qlt (-423, 320) (-3377, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-423, 320) (-3377, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell003 :
    qlt (-3377, 2560) (-337, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3377, 2560) (-337, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell004 :
    qlt (-337, 256) (-3363, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-337, 256) (-3363, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell005 :
    qlt (-3363, 2560) (-839, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3363, 2560) (-839, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell006 :
    qlt (-839, 640) (-3349, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-839, 640) (-3349, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell007 :
    qlt (-3349, 2560) (-1671, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3349, 2560) (-1671, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell008 :
    qlt (-1671, 1280) (-667, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1671, 1280) (-667, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell009 :
    qlt (-667, 512) (-13, 10) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-667, 512) (-13, 10)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell010 :
    qlt (-13, 10) (-3321, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-13, 10) (-3321, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_030_cell011 :
    qlt (-3321, 2560) (-1657, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3321, 2560) (-1657, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_030 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_030_b = true := by
  simp only [q2F_zneg_030_b, cellsOK, root088_m3_q2F_zneg_030_cell000.1, root088_m3_q2F_zneg_030_cell000.2, root088_m3_q2F_zneg_030_cell001.1, root088_m3_q2F_zneg_030_cell001.2, root088_m3_q2F_zneg_030_cell002.1, root088_m3_q2F_zneg_030_cell002.2, root088_m3_q2F_zneg_030_cell003.1, root088_m3_q2F_zneg_030_cell003.2, root088_m3_q2F_zneg_030_cell004.1, root088_m3_q2F_zneg_030_cell004.2, root088_m3_q2F_zneg_030_cell005.1, root088_m3_q2F_zneg_030_cell005.2, root088_m3_q2F_zneg_030_cell006.1, root088_m3_q2F_zneg_030_cell006.2, root088_m3_q2F_zneg_030_cell007.1, root088_m3_q2F_zneg_030_cell007.2, root088_m3_q2F_zneg_030_cell008.1, root088_m3_q2F_zneg_030_cell008.2, root088_m3_q2F_zneg_030_cell009.1, root088_m3_q2F_zneg_030_cell009.2, root088_m3_q2F_zneg_030_cell010.1, root088_m3_q2F_zneg_030_cell010.2, root088_m3_q2F_zneg_030_cell011.1, root088_m3_q2F_zneg_030_cell011.2, Bool.true_and]

/-- Breakpoints of cells 372..383 of piece `zneg` (q = 2). -/
def q2F_zneg_031_b : List QF := [
  (-1657, 1280), (-3307, 2560), (-165, 128), (-3293, 2560),
  (-1643, 1280), (-3279, 2560), (-409, 320), (-653, 512),
  (-1629, 1280), (-3251, 2560), (-811, 640), (-3237, 2560),
  (-323, 256)]

private theorem root088_m3_q2F_zneg_031_cell000 :
    qlt (-1657, 1280) (-3307, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1657, 1280) (-3307, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell001 :
    qlt (-3307, 2560) (-165, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3307, 2560) (-165, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell002 :
    qlt (-165, 128) (-3293, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-165, 128) (-3293, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell003 :
    qlt (-3293, 2560) (-1643, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3293, 2560) (-1643, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell004 :
    qlt (-1643, 1280) (-3279, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1643, 1280) (-3279, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell005 :
    qlt (-3279, 2560) (-409, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3279, 2560) (-409, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell006 :
    qlt (-409, 320) (-653, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-409, 320) (-653, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell007 :
    qlt (-653, 512) (-1629, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-653, 512) (-1629, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell008 :
    qlt (-1629, 1280) (-3251, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1629, 1280) (-3251, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell009 :
    qlt (-3251, 2560) (-811, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3251, 2560) (-811, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell010 :
    qlt (-811, 640) (-3237, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-811, 640) (-3237, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_031_cell011 :
    qlt (-3237, 2560) (-323, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3237, 2560) (-323, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_031 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_031_b = true := by
  simp only [q2F_zneg_031_b, cellsOK, root088_m3_q2F_zneg_031_cell000.1, root088_m3_q2F_zneg_031_cell000.2, root088_m3_q2F_zneg_031_cell001.1, root088_m3_q2F_zneg_031_cell001.2, root088_m3_q2F_zneg_031_cell002.1, root088_m3_q2F_zneg_031_cell002.2, root088_m3_q2F_zneg_031_cell003.1, root088_m3_q2F_zneg_031_cell003.2, root088_m3_q2F_zneg_031_cell004.1, root088_m3_q2F_zneg_031_cell004.2, root088_m3_q2F_zneg_031_cell005.1, root088_m3_q2F_zneg_031_cell005.2, root088_m3_q2F_zneg_031_cell006.1, root088_m3_q2F_zneg_031_cell006.2, root088_m3_q2F_zneg_031_cell007.1, root088_m3_q2F_zneg_031_cell007.2, root088_m3_q2F_zneg_031_cell008.1, root088_m3_q2F_zneg_031_cell008.2, root088_m3_q2F_zneg_031_cell009.1, root088_m3_q2F_zneg_031_cell009.2, root088_m3_q2F_zneg_031_cell010.1, root088_m3_q2F_zneg_031_cell010.2, root088_m3_q2F_zneg_031_cell011.1, root088_m3_q2F_zneg_031_cell011.2, Bool.true_and]

/-- Breakpoints of cells 384..395 of piece `zneg` (q = 2). -/
def q2F_zneg_032_b : List QF := [
  (-323, 256), (-3223, 2560), (-201, 160), (-3209, 2560),
  (-1601, 1280), (-639, 512), (-797, 640), (-3181, 2560),
  (-1587, 1280), (-3167, 2560), (-79, 64), (-3153, 2560),
  (-1573, 1280)]

private theorem root088_m3_q2F_zneg_032_cell000 :
    qlt (-323, 256) (-3223, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-323, 256) (-3223, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell001 :
    qlt (-3223, 2560) (-201, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3223, 2560) (-201, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell002 :
    qlt (-201, 160) (-3209, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-201, 160) (-3209, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell003 :
    qlt (-3209, 2560) (-1601, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3209, 2560) (-1601, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell004 :
    qlt (-1601, 1280) (-639, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1601, 1280) (-639, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell005 :
    qlt (-639, 512) (-797, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-639, 512) (-797, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell006 :
    qlt (-797, 640) (-3181, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-797, 640) (-3181, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell007 :
    qlt (-3181, 2560) (-1587, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3181, 2560) (-1587, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell008 :
    qlt (-1587, 1280) (-3167, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1587, 1280) (-3167, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell009 :
    qlt (-3167, 2560) (-79, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3167, 2560) (-79, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell010 :
    qlt (-79, 64) (-3153, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-79, 64) (-3153, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_032_cell011 :
    qlt (-3153, 2560) (-1573, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3153, 2560) (-1573, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_032 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_032_b = true := by
  simp only [q2F_zneg_032_b, cellsOK, root088_m3_q2F_zneg_032_cell000.1, root088_m3_q2F_zneg_032_cell000.2, root088_m3_q2F_zneg_032_cell001.1, root088_m3_q2F_zneg_032_cell001.2, root088_m3_q2F_zneg_032_cell002.1, root088_m3_q2F_zneg_032_cell002.2, root088_m3_q2F_zneg_032_cell003.1, root088_m3_q2F_zneg_032_cell003.2, root088_m3_q2F_zneg_032_cell004.1, root088_m3_q2F_zneg_032_cell004.2, root088_m3_q2F_zneg_032_cell005.1, root088_m3_q2F_zneg_032_cell005.2, root088_m3_q2F_zneg_032_cell006.1, root088_m3_q2F_zneg_032_cell006.2, root088_m3_q2F_zneg_032_cell007.1, root088_m3_q2F_zneg_032_cell007.2, root088_m3_q2F_zneg_032_cell008.1, root088_m3_q2F_zneg_032_cell008.2, root088_m3_q2F_zneg_032_cell009.1, root088_m3_q2F_zneg_032_cell009.2, root088_m3_q2F_zneg_032_cell010.1, root088_m3_q2F_zneg_032_cell010.2, root088_m3_q2F_zneg_032_cell011.1, root088_m3_q2F_zneg_032_cell011.2, Bool.true_and]

/-- Breakpoints of cells 396..407 of piece `zneg` (q = 2). -/
def q2F_zneg_033_b : List QF := [
  (-1573, 1280), (-3139, 2560), (-783, 640), (-625, 512),
  (-1559, 1280), (-3111, 2560), (-97, 80), (-3097, 2560),
  (-309, 256), (-3083, 2560), (-769, 640), (-3069, 2560),
  (-1531, 1280)]

private theorem root088_m3_q2F_zneg_033_cell000 :
    qlt (-1573, 1280) (-3139, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1573, 1280) (-3139, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell001 :
    qlt (-3139, 2560) (-783, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3139, 2560) (-783, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell002 :
    qlt (-783, 640) (-625, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-783, 640) (-625, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell003 :
    qlt (-625, 512) (-1559, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-625, 512) (-1559, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell004 :
    qlt (-1559, 1280) (-3111, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1559, 1280) (-3111, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell005 :
    qlt (-3111, 2560) (-97, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3111, 2560) (-97, 80)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell006 :
    qlt (-97, 80) (-3097, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-97, 80) (-3097, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell007 :
    qlt (-3097, 2560) (-309, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3097, 2560) (-309, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell008 :
    qlt (-309, 256) (-3083, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-309, 256) (-3083, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell009 :
    qlt (-3083, 2560) (-769, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3083, 2560) (-769, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell010 :
    qlt (-769, 640) (-3069, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-769, 640) (-3069, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_033_cell011 :
    qlt (-3069, 2560) (-1531, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3069, 2560) (-1531, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_033 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_033_b = true := by
  simp only [q2F_zneg_033_b, cellsOK, root088_m3_q2F_zneg_033_cell000.1, root088_m3_q2F_zneg_033_cell000.2, root088_m3_q2F_zneg_033_cell001.1, root088_m3_q2F_zneg_033_cell001.2, root088_m3_q2F_zneg_033_cell002.1, root088_m3_q2F_zneg_033_cell002.2, root088_m3_q2F_zneg_033_cell003.1, root088_m3_q2F_zneg_033_cell003.2, root088_m3_q2F_zneg_033_cell004.1, root088_m3_q2F_zneg_033_cell004.2, root088_m3_q2F_zneg_033_cell005.1, root088_m3_q2F_zneg_033_cell005.2, root088_m3_q2F_zneg_033_cell006.1, root088_m3_q2F_zneg_033_cell006.2, root088_m3_q2F_zneg_033_cell007.1, root088_m3_q2F_zneg_033_cell007.2, root088_m3_q2F_zneg_033_cell008.1, root088_m3_q2F_zneg_033_cell008.2, root088_m3_q2F_zneg_033_cell009.1, root088_m3_q2F_zneg_033_cell009.2, root088_m3_q2F_zneg_033_cell010.1, root088_m3_q2F_zneg_033_cell010.2, root088_m3_q2F_zneg_033_cell011.1, root088_m3_q2F_zneg_033_cell011.2, Bool.true_and]

/-- Breakpoints of cells 408..419 of piece `zneg` (q = 2). -/
def q2F_zneg_034_b : List QF := [
  (-1531, 1280), (-611, 512), (-381, 320), (-3041, 2560),
  (-1517, 1280), (-3027, 2560), (-151, 128), (-3013, 2560),
  (-1503, 1280), (-2999, 2560), (-187, 160), (-597, 512),
  (-1489, 1280)]

private theorem root088_m3_q2F_zneg_034_cell000 :
    qlt (-1531, 1280) (-611, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1531, 1280) (-611, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell001 :
    qlt (-611, 512) (-381, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-611, 512) (-381, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell002 :
    qlt (-381, 320) (-3041, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-381, 320) (-3041, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell003 :
    qlt (-3041, 2560) (-1517, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3041, 2560) (-1517, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell004 :
    qlt (-1517, 1280) (-3027, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1517, 1280) (-3027, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell005 :
    qlt (-3027, 2560) (-151, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3027, 2560) (-151, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell006 :
    qlt (-151, 128) (-3013, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-151, 128) (-3013, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell007 :
    qlt (-3013, 2560) (-1503, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3013, 2560) (-1503, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell008 :
    qlt (-1503, 1280) (-2999, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1503, 1280) (-2999, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell009 :
    qlt (-2999, 2560) (-187, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2999, 2560) (-187, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell010 :
    qlt (-187, 160) (-597, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-187, 160) (-597, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_034_cell011 :
    qlt (-597, 512) (-1489, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-597, 512) (-1489, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_034 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_034_b = true := by
  simp only [q2F_zneg_034_b, cellsOK, root088_m3_q2F_zneg_034_cell000.1, root088_m3_q2F_zneg_034_cell000.2, root088_m3_q2F_zneg_034_cell001.1, root088_m3_q2F_zneg_034_cell001.2, root088_m3_q2F_zneg_034_cell002.1, root088_m3_q2F_zneg_034_cell002.2, root088_m3_q2F_zneg_034_cell003.1, root088_m3_q2F_zneg_034_cell003.2, root088_m3_q2F_zneg_034_cell004.1, root088_m3_q2F_zneg_034_cell004.2, root088_m3_q2F_zneg_034_cell005.1, root088_m3_q2F_zneg_034_cell005.2, root088_m3_q2F_zneg_034_cell006.1, root088_m3_q2F_zneg_034_cell006.2, root088_m3_q2F_zneg_034_cell007.1, root088_m3_q2F_zneg_034_cell007.2, root088_m3_q2F_zneg_034_cell008.1, root088_m3_q2F_zneg_034_cell008.2, root088_m3_q2F_zneg_034_cell009.1, root088_m3_q2F_zneg_034_cell009.2, root088_m3_q2F_zneg_034_cell010.1, root088_m3_q2F_zneg_034_cell010.2, root088_m3_q2F_zneg_034_cell011.1, root088_m3_q2F_zneg_034_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
