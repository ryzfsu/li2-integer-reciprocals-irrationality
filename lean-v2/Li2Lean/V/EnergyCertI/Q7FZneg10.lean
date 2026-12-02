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

/-- Breakpoints of cells 780..792 of piece `zneg` (q = 7). -/
def q7F_zneg_060_b : List QF := [
  (-469, 160), (-117, 40), (-467, 160), (-233, 80),
  (-93, 32), (-29, 10), (-463, 160), (-231, 80),
  (-461, 160), (-23, 8), (-459, 160), (-229, 80),
  (-457, 160), (-57, 20)]

private theorem q7F_zneg_060_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-469, 160) (-117, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-117, 40) (-467, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-467, 160) (-233, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-233, 80) (-93, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-93, 32) (-29, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 10) (-463, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-463, 160) (-231, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-231, 80) (-461, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-461, 160) (-23, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 8) (-459, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-459, 160) (-229, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-229, 80) (-457, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_060_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-457, 160) (-57, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_060 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_060_b = true := by
  simp only [q7F_zneg_060_b, cellsOK, q7F_zneg_060_cell0, q7F_zneg_060_cell1, q7F_zneg_060_cell2, q7F_zneg_060_cell3, q7F_zneg_060_cell4, q7F_zneg_060_cell5, q7F_zneg_060_cell6, q7F_zneg_060_cell7, q7F_zneg_060_cell8, q7F_zneg_060_cell9, q7F_zneg_060_cell10, q7F_zneg_060_cell11, q7F_zneg_060_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 793..805 of piece `zneg` (q = 7). -/
def q7F_zneg_061_b : List QF := [
  (-57, 20), (-91, 32), (-227, 80), (-453, 160),
  (-113, 40), (-451, 160), (-45, 16), (-449, 160),
  (-14, 5), (-447, 160), (-223, 80), (-89, 32),
  (-111, 40), (-443, 160)]

private theorem q7F_zneg_061_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-57, 20) (-91, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-91, 32) (-227, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-227, 80) (-453, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-453, 160) (-113, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-113, 40) (-451, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-451, 160) (-45, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-45, 16) (-449, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-449, 160) (-14, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-14, 5) (-447, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-447, 160) (-223, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-223, 80) (-89, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-89, 32) (-111, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_061_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-111, 40) (-443, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_061 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_061_b = true := by
  simp only [q7F_zneg_061_b, cellsOK, q7F_zneg_061_cell0, q7F_zneg_061_cell1, q7F_zneg_061_cell2, q7F_zneg_061_cell3, q7F_zneg_061_cell4, q7F_zneg_061_cell5, q7F_zneg_061_cell6, q7F_zneg_061_cell7, q7F_zneg_061_cell8, q7F_zneg_061_cell9, q7F_zneg_061_cell10, q7F_zneg_061_cell11, q7F_zneg_061_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 806..818 of piece `zneg` (q = 7). -/
def q7F_zneg_062_b : List QF := [
  (-443, 160), (-221, 80), (-441, 160), (-11, 4),
  (-439, 160), (-219, 80), (-437, 160), (-109, 40),
  (-87, 32), (-217, 80), (-433, 160), (-27, 10),
  (-431, 160), (-43, 16)]

private theorem q7F_zneg_062_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-443, 160) (-221, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-221, 80) (-441, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-441, 160) (-11, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-11, 4) (-439, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-439, 160) (-219, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-219, 80) (-437, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-437, 160) (-109, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-109, 40) (-87, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-87, 32) (-217, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-217, 80) (-433, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-433, 160) (-27, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 10) (-431, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_062_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-431, 160) (-43, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_062 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_062_b = true := by
  simp only [q7F_zneg_062_b, cellsOK, q7F_zneg_062_cell0, q7F_zneg_062_cell1, q7F_zneg_062_cell2, q7F_zneg_062_cell3, q7F_zneg_062_cell4, q7F_zneg_062_cell5, q7F_zneg_062_cell6, q7F_zneg_062_cell7, q7F_zneg_062_cell8, q7F_zneg_062_cell9, q7F_zneg_062_cell10, q7F_zneg_062_cell11, q7F_zneg_062_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 819..831 of piece `zneg` (q = 7). -/
def q7F_zneg_063_b : List QF := [
  (-43, 16), (-429, 160), (-107, 40), (-427, 160),
  (-213, 80), (-85, 32), (-53, 20), (-423, 160),
  (-211, 80), (-421, 160), (-21, 8), (-419, 160),
  (-209, 80), (-417, 160)]

private theorem q7F_zneg_063_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 16) (-429, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-429, 160) (-107, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-107, 40) (-427, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-427, 160) (-213, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-213, 80) (-85, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-85, 32) (-53, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 20) (-423, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-423, 160) (-211, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-211, 80) (-421, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-421, 160) (-21, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 8) (-419, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-419, 160) (-209, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_063_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-209, 80) (-417, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_063 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_063_b = true := by
  simp only [q7F_zneg_063_b, cellsOK, q7F_zneg_063_cell0, q7F_zneg_063_cell1, q7F_zneg_063_cell2, q7F_zneg_063_cell3, q7F_zneg_063_cell4, q7F_zneg_063_cell5, q7F_zneg_063_cell6, q7F_zneg_063_cell7, q7F_zneg_063_cell8, q7F_zneg_063_cell9, q7F_zneg_063_cell10, q7F_zneg_063_cell11, q7F_zneg_063_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 832..844 of piece `zneg` (q = 7). -/
def q7F_zneg_064_b : List QF := [
  (-417, 160), (-13, 5), (-83, 32), (-207, 80),
  (-413, 160), (-103, 40), (-411, 160), (-41, 16),
  (-409, 160), (-51, 20), (-407, 160), (-203, 80),
  (-81, 32), (-101, 40)]

private theorem q7F_zneg_064_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-417, 160) (-13, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 5) (-83, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-83, 32) (-207, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-207, 80) (-413, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-413, 160) (-103, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-103, 40) (-411, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-411, 160) (-41, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 16) (-409, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-409, 160) (-51, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 20) (-407, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-407, 160) (-203, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-203, 80) (-81, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_064_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-81, 32) (-101, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_064 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_064_b = true := by
  simp only [q7F_zneg_064_b, cellsOK, q7F_zneg_064_cell0, q7F_zneg_064_cell1, q7F_zneg_064_cell2, q7F_zneg_064_cell3, q7F_zneg_064_cell4, q7F_zneg_064_cell5, q7F_zneg_064_cell6, q7F_zneg_064_cell7, q7F_zneg_064_cell8, q7F_zneg_064_cell9, q7F_zneg_064_cell10, q7F_zneg_064_cell11, q7F_zneg_064_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 845..857 of piece `zneg` (q = 7). -/
def q7F_zneg_065_b : List QF := [
  (-101, 40), (-403, 160), (-201, 80), (-401, 160),
  (-5, 2), (-399, 160), (-199, 80), (-397, 160),
  (-99, 40), (-79, 32), (-197, 80), (-393, 160),
  (-49, 20), (-391, 160)]

private theorem q7F_zneg_065_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-101, 40) (-403, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-403, 160) (-201, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-201, 80) (-401, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-401, 160) (-5, 2)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-5, 2) (-399, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-399, 160) (-199, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-199, 80) (-397, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-397, 160) (-99, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-99, 40) (-79, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-79, 32) (-197, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-197, 80) (-393, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-393, 160) (-49, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_065_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 20) (-391, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_065 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_065_b = true := by
  simp only [q7F_zneg_065_b, cellsOK, q7F_zneg_065_cell0, q7F_zneg_065_cell1, q7F_zneg_065_cell2, q7F_zneg_065_cell3, q7F_zneg_065_cell4, q7F_zneg_065_cell5, q7F_zneg_065_cell6, q7F_zneg_065_cell7, q7F_zneg_065_cell8, q7F_zneg_065_cell9, q7F_zneg_065_cell10, q7F_zneg_065_cell11, q7F_zneg_065_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
