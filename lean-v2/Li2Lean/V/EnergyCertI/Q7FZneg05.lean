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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 390..402 of piece `zneg` (q = 7). -/
def q7F_zneg_030_b : List QF := [
  (-859, 160), (-429, 80), (-857, 160), (-107, 20),
  (-171, 32), (-427, 80), (-853, 160), (-213, 40),
  (-851, 160), (-85, 16), (-849, 160), (-53, 10),
  (-847, 160), (-423, 80)]

private theorem q7F_zneg_030_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-859, 160) (-429, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-429, 80) (-857, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-857, 160) (-107, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-107, 20) (-171, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-171, 32) (-427, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-427, 80) (-853, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-853, 160) (-213, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-213, 40) (-851, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-851, 160) (-85, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-85, 16) (-849, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-849, 160) (-53, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 10) (-847, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_030_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-847, 160) (-423, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_030 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_030_b = true := by
  simp only [q7F_zneg_030_b, cellsOK, q7F_zneg_030_cell0, q7F_zneg_030_cell1, q7F_zneg_030_cell2, q7F_zneg_030_cell3, q7F_zneg_030_cell4, q7F_zneg_030_cell5, q7F_zneg_030_cell6, q7F_zneg_030_cell7, q7F_zneg_030_cell8, q7F_zneg_030_cell9, q7F_zneg_030_cell10, q7F_zneg_030_cell11, q7F_zneg_030_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 403..415 of piece `zneg` (q = 7). -/
def q7F_zneg_031_b : List QF := [
  (-423, 80), (-169, 32), (-211, 40), (-843, 160),
  (-421, 80), (-841, 160), (-21, 4), (-839, 160),
  (-419, 80), (-837, 160), (-209, 40), (-167, 32),
  (-417, 80), (-833, 160)]

private theorem q7F_zneg_031_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-423, 80) (-169, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-169, 32) (-211, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-211, 40) (-843, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-843, 160) (-421, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-421, 80) (-841, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-841, 160) (-21, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 4) (-839, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-839, 160) (-419, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-419, 80) (-837, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-837, 160) (-209, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-209, 40) (-167, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-167, 32) (-417, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_031_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-417, 80) (-833, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_031 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_031_b = true := by
  simp only [q7F_zneg_031_b, cellsOK, q7F_zneg_031_cell0, q7F_zneg_031_cell1, q7F_zneg_031_cell2, q7F_zneg_031_cell3, q7F_zneg_031_cell4, q7F_zneg_031_cell5, q7F_zneg_031_cell6, q7F_zneg_031_cell7, q7F_zneg_031_cell8, q7F_zneg_031_cell9, q7F_zneg_031_cell10, q7F_zneg_031_cell11, q7F_zneg_031_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 416..428 of piece `zneg` (q = 7). -/
def q7F_zneg_032_b : List QF := [
  (-833, 160), (-26, 5), (-831, 160), (-83, 16),
  (-829, 160), (-207, 40), (-827, 160), (-413, 80),
  (-165, 32), (-103, 20), (-823, 160), (-411, 80),
  (-821, 160), (-41, 8)]

private theorem q7F_zneg_032_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-833, 160) (-26, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-26, 5) (-831, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-831, 160) (-83, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-83, 16) (-829, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-829, 160) (-207, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-207, 40) (-827, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-827, 160) (-413, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-413, 80) (-165, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-165, 32) (-103, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-103, 20) (-823, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-823, 160) (-411, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-411, 80) (-821, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_032_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-821, 160) (-41, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_032 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_032_b = true := by
  simp only [q7F_zneg_032_b, cellsOK, q7F_zneg_032_cell0, q7F_zneg_032_cell1, q7F_zneg_032_cell2, q7F_zneg_032_cell3, q7F_zneg_032_cell4, q7F_zneg_032_cell5, q7F_zneg_032_cell6, q7F_zneg_032_cell7, q7F_zneg_032_cell8, q7F_zneg_032_cell9, q7F_zneg_032_cell10, q7F_zneg_032_cell11, q7F_zneg_032_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 429..441 of piece `zneg` (q = 7). -/
def q7F_zneg_033_b : List QF := [
  (-41, 8), (-819, 160), (-409, 80), (-817, 160),
  (-51, 10), (-163, 32), (-407, 80), (-813, 160),
  (-203, 40), (-811, 160), (-81, 16), (-809, 160),
  (-101, 20), (-807, 160)]

private theorem q7F_zneg_033_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 8) (-819, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-819, 160) (-409, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-409, 80) (-817, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-817, 160) (-51, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 10) (-163, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-163, 32) (-407, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-407, 80) (-813, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-813, 160) (-203, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-203, 40) (-811, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-811, 160) (-81, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-81, 16) (-809, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-809, 160) (-101, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_033_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-101, 20) (-807, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_033 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_033_b = true := by
  simp only [q7F_zneg_033_b, cellsOK, q7F_zneg_033_cell0, q7F_zneg_033_cell1, q7F_zneg_033_cell2, q7F_zneg_033_cell3, q7F_zneg_033_cell4, q7F_zneg_033_cell5, q7F_zneg_033_cell6, q7F_zneg_033_cell7, q7F_zneg_033_cell8, q7F_zneg_033_cell9, q7F_zneg_033_cell10, q7F_zneg_033_cell11, q7F_zneg_033_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 442..454 of piece `zneg` (q = 7). -/
def q7F_zneg_034_b : List QF := [
  (-807, 160), (-403, 80), (-161, 32), (-201, 40),
  (-803, 160), (-401, 80), (-801, 160), (-5, 1),
  (-799, 160), (-399, 80), (-797, 160), (-199, 40),
  (-159, 32), (-397, 80)]

private theorem q7F_zneg_034_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-807, 160) (-403, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-403, 80) (-161, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-161, 32) (-201, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-201, 40) (-803, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-803, 160) (-401, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-401, 80) (-801, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-801, 160) (-5, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-5, 1) (-799, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-799, 160) (-399, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-399, 80) (-797, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-797, 160) (-199, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-199, 40) (-159, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_034_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-159, 32) (-397, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_034 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_034_b = true := by
  simp only [q7F_zneg_034_b, cellsOK, q7F_zneg_034_cell0, q7F_zneg_034_cell1, q7F_zneg_034_cell2, q7F_zneg_034_cell3, q7F_zneg_034_cell4, q7F_zneg_034_cell5, q7F_zneg_034_cell6, q7F_zneg_034_cell7, q7F_zneg_034_cell8, q7F_zneg_034_cell9, q7F_zneg_034_cell10, q7F_zneg_034_cell11, q7F_zneg_034_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 455..467 of piece `zneg` (q = 7). -/
def q7F_zneg_035_b : List QF := [
  (-397, 80), (-793, 160), (-99, 20), (-791, 160),
  (-79, 16), (-789, 160), (-197, 40), (-787, 160),
  (-393, 80), (-157, 32), (-49, 10), (-783, 160),
  (-391, 80), (-781, 160)]

private theorem q7F_zneg_035_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-397, 80) (-793, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-793, 160) (-99, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-99, 20) (-791, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-791, 160) (-79, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-79, 16) (-789, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-789, 160) (-197, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-197, 40) (-787, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-787, 160) (-393, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-393, 80) (-157, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-157, 32) (-49, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 10) (-783, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-783, 160) (-391, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_035_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-391, 80) (-781, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_035 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_035_b = true := by
  simp only [q7F_zneg_035_b, cellsOK, q7F_zneg_035_cell0, q7F_zneg_035_cell1, q7F_zneg_035_cell2, q7F_zneg_035_cell3, q7F_zneg_035_cell4, q7F_zneg_035_cell5, q7F_zneg_035_cell6, q7F_zneg_035_cell7, q7F_zneg_035_cell8, q7F_zneg_035_cell9, q7F_zneg_035_cell10, q7F_zneg_035_cell11, q7F_zneg_035_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
