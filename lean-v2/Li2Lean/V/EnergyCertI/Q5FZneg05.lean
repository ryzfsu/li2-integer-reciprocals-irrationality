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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 390..402 of piece `zneg` (q = 5). -/
def q5F_zneg_030_b : List QF := [
  (-9599, 2560), (-2397, 640), (-9577, 2560), (-4783, 1280),
  (-1911, 512), (-1193, 320), (-9533, 2560), (-4761, 1280),
  (-9511, 2560), (-475, 128), (-9489, 2560), (-4739, 1280),
  (-9467, 2560), (-591, 160)]

private theorem q5F_zneg_030_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9599, 2560) (-2397, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2397, 640) (-9577, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9577, 2560) (-4783, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4783, 1280) (-1911, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1911, 512) (-1193, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1193, 320) (-9533, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9533, 2560) (-4761, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4761, 1280) (-9511, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9511, 2560) (-475, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-475, 128) (-9489, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9489, 2560) (-4739, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4739, 1280) (-9467, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_030_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9467, 2560) (-591, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_030 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_030_b = true := by
  simp only [q5F_zneg_030_b, cellsOK, q5F_zneg_030_cell0, q5F_zneg_030_cell1, q5F_zneg_030_cell2, q5F_zneg_030_cell3, q5F_zneg_030_cell4, q5F_zneg_030_cell5, q5F_zneg_030_cell6, q5F_zneg_030_cell7, q5F_zneg_030_cell8, q5F_zneg_030_cell9, q5F_zneg_030_cell10, q5F_zneg_030_cell11, q5F_zneg_030_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 403..415 of piece `zneg` (q = 5). -/
def q5F_zneg_031_b : List QF := [
  (-591, 160), (-1889, 512), (-4717, 1280), (-9423, 2560),
  (-2353, 640), (-9401, 2560), (-939, 256), (-9379, 2560),
  (-1171, 320), (-9357, 2560), (-4673, 1280), (-1867, 512),
  (-2331, 640), (-9313, 2560)]

private theorem q5F_zneg_031_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-591, 160) (-1889, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1889, 512) (-4717, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4717, 1280) (-9423, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9423, 2560) (-2353, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2353, 640) (-9401, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9401, 2560) (-939, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-939, 256) (-9379, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9379, 2560) (-1171, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1171, 320) (-9357, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9357, 2560) (-4673, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4673, 1280) (-1867, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1867, 512) (-2331, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_031_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2331, 640) (-9313, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_031 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_031_b = true := by
  simp only [q5F_zneg_031_b, cellsOK, q5F_zneg_031_cell0, q5F_zneg_031_cell1, q5F_zneg_031_cell2, q5F_zneg_031_cell3, q5F_zneg_031_cell4, q5F_zneg_031_cell5, q5F_zneg_031_cell6, q5F_zneg_031_cell7, q5F_zneg_031_cell8, q5F_zneg_031_cell9, q5F_zneg_031_cell10, q5F_zneg_031_cell11, q5F_zneg_031_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 416..428 of piece `zneg` (q = 5). -/
def q5F_zneg_032_b : List QF := [
  (-9313, 2560), (-4651, 1280), (-9291, 2560), (-29, 8),
  (-9269, 2560), (-4629, 1280), (-9247, 2560), (-2309, 640),
  (-1845, 512), (-4607, 1280), (-9203, 2560), (-1149, 320),
  (-9181, 2560), (-917, 256)]

private theorem q5F_zneg_032_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9313, 2560) (-4651, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4651, 1280) (-9291, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9291, 2560) (-29, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-29, 8) (-9269, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9269, 2560) (-4629, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4629, 1280) (-9247, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9247, 2560) (-2309, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2309, 640) (-1845, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1845, 512) (-4607, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4607, 1280) (-9203, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9203, 2560) (-1149, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1149, 320) (-9181, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_032_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9181, 2560) (-917, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_032 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_032_b = true := by
  simp only [q5F_zneg_032_b, cellsOK, q5F_zneg_032_cell0, q5F_zneg_032_cell1, q5F_zneg_032_cell2, q5F_zneg_032_cell3, q5F_zneg_032_cell4, q5F_zneg_032_cell5, q5F_zneg_032_cell6, q5F_zneg_032_cell7, q5F_zneg_032_cell8, q5F_zneg_032_cell9, q5F_zneg_032_cell10, q5F_zneg_032_cell11, q5F_zneg_032_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 429..441 of piece `zneg` (q = 5). -/
def q5F_zneg_033_b : List QF := [
  (-917, 256), (-9159, 2560), (-2287, 640), (-9137, 2560),
  (-4563, 1280), (-1823, 512), (-569, 160), (-9093, 2560),
  (-4541, 1280), (-9071, 2560), (-453, 128), (-9049, 2560),
  (-4519, 1280), (-9027, 2560)]

private theorem q5F_zneg_033_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-917, 256) (-9159, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9159, 2560) (-2287, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2287, 640) (-9137, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9137, 2560) (-4563, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4563, 1280) (-1823, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1823, 512) (-569, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-569, 160) (-9093, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9093, 2560) (-4541, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4541, 1280) (-9071, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9071, 2560) (-453, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-453, 128) (-9049, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9049, 2560) (-4519, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_033_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4519, 1280) (-9027, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_033 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_033_b = true := by
  simp only [q5F_zneg_033_b, cellsOK, q5F_zneg_033_cell0, q5F_zneg_033_cell1, q5F_zneg_033_cell2, q5F_zneg_033_cell3, q5F_zneg_033_cell4, q5F_zneg_033_cell5, q5F_zneg_033_cell6, q5F_zneg_033_cell7, q5F_zneg_033_cell8, q5F_zneg_033_cell9, q5F_zneg_033_cell10, q5F_zneg_033_cell11, q5F_zneg_033_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 442..454 of piece `zneg` (q = 5). -/
def q5F_zneg_034_b : List QF := [
  (-9027, 2560), (-1127, 320), (-1801, 512), (-4497, 1280),
  (-8983, 2560), (-2243, 640), (-8961, 2560), (-895, 256),
  (-8939, 2560), (-279, 80), (-8917, 2560), (-4453, 1280),
  (-1779, 512), (-2221, 640)]

private theorem q5F_zneg_034_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9027, 2560) (-1127, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1127, 320) (-1801, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1801, 512) (-4497, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4497, 1280) (-8983, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8983, 2560) (-2243, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2243, 640) (-8961, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8961, 2560) (-895, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-895, 256) (-8939, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8939, 2560) (-279, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-279, 80) (-8917, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8917, 2560) (-4453, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4453, 1280) (-1779, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_034_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1779, 512) (-2221, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_034 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_034_b = true := by
  simp only [q5F_zneg_034_b, cellsOK, q5F_zneg_034_cell0, q5F_zneg_034_cell1, q5F_zneg_034_cell2, q5F_zneg_034_cell3, q5F_zneg_034_cell4, q5F_zneg_034_cell5, q5F_zneg_034_cell6, q5F_zneg_034_cell7, q5F_zneg_034_cell8, q5F_zneg_034_cell9, q5F_zneg_034_cell10, q5F_zneg_034_cell11, q5F_zneg_034_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 455..467 of piece `zneg` (q = 5). -/
def q5F_zneg_035_b : List QF := [
  (-2221, 640), (-8873, 2560), (-4431, 1280), (-8851, 2560),
  (-221, 64), (-8829, 2560), (-4409, 1280), (-8807, 2560),
  (-2199, 640), (-1757, 512), (-4387, 1280), (-8763, 2560),
  (-547, 160), (-8741, 2560)]

private theorem q5F_zneg_035_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2221, 640) (-8873, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8873, 2560) (-4431, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4431, 1280) (-8851, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8851, 2560) (-221, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-221, 64) (-8829, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8829, 2560) (-4409, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4409, 1280) (-8807, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8807, 2560) (-2199, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2199, 640) (-1757, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1757, 512) (-4387, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4387, 1280) (-8763, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-8763, 2560) (-547, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_035_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-547, 160) (-8741, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_035 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_035_b = true := by
  simp only [q5F_zneg_035_b, cellsOK, q5F_zneg_035_cell0, q5F_zneg_035_cell1, q5F_zneg_035_cell2, q5F_zneg_035_cell3, q5F_zneg_035_cell4, q5F_zneg_035_cell5, q5F_zneg_035_cell6, q5F_zneg_035_cell7, q5F_zneg_035_cell8, q5F_zneg_035_cell9, q5F_zneg_035_cell10, q5F_zneg_035_cell11, q5F_zneg_035_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
