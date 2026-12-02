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

/-- Breakpoints of cells 546..558 of piece `zneg` (q = 7). -/
def q7F_zneg_042_b : List QF := [
  (-703, 160), (-351, 80), (-701, 160), (-35, 8),
  (-699, 160), (-349, 80), (-697, 160), (-87, 20),
  (-139, 32), (-347, 80), (-693, 160), (-173, 40),
  (-691, 160), (-69, 16)]

private theorem q7F_zneg_042_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-703, 160) (-351, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-351, 80) (-701, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-701, 160) (-35, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-35, 8) (-699, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-699, 160) (-349, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-349, 80) (-697, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-697, 160) (-87, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-87, 20) (-139, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-139, 32) (-347, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-347, 80) (-693, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-693, 160) (-173, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-173, 40) (-691, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_042_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-691, 160) (-69, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_042 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_042_b = true := by
  simp only [q7F_zneg_042_b, cellsOK, q7F_zneg_042_cell0, q7F_zneg_042_cell1, q7F_zneg_042_cell2, q7F_zneg_042_cell3, q7F_zneg_042_cell4, q7F_zneg_042_cell5, q7F_zneg_042_cell6, q7F_zneg_042_cell7, q7F_zneg_042_cell8, q7F_zneg_042_cell9, q7F_zneg_042_cell10, q7F_zneg_042_cell11, q7F_zneg_042_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 559..571 of piece `zneg` (q = 7). -/
def q7F_zneg_043_b : List QF := [
  (-69, 16), (-689, 160), (-43, 10), (-687, 160),
  (-343, 80), (-137, 32), (-171, 40), (-683, 160),
  (-341, 80), (-681, 160), (-17, 4), (-679, 160),
  (-339, 80), (-677, 160)]

private theorem q7F_zneg_043_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-69, 16) (-689, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-689, 160) (-43, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 10) (-687, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-687, 160) (-343, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-343, 80) (-137, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-137, 32) (-171, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-171, 40) (-683, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-683, 160) (-341, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-341, 80) (-681, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-681, 160) (-17, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17, 4) (-679, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-679, 160) (-339, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_043_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-339, 80) (-677, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_043 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_043_b = true := by
  simp only [q7F_zneg_043_b, cellsOK, q7F_zneg_043_cell0, q7F_zneg_043_cell1, q7F_zneg_043_cell2, q7F_zneg_043_cell3, q7F_zneg_043_cell4, q7F_zneg_043_cell5, q7F_zneg_043_cell6, q7F_zneg_043_cell7, q7F_zneg_043_cell8, q7F_zneg_043_cell9, q7F_zneg_043_cell10, q7F_zneg_043_cell11, q7F_zneg_043_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 572..584 of piece `zneg` (q = 7). -/
def q7F_zneg_044_b : List QF := [
  (-677, 160), (-169, 40), (-135, 32), (-337, 80),
  (-673, 160), (-21, 5), (-671, 160), (-67, 16),
  (-669, 160), (-167, 40), (-667, 160), (-333, 80),
  (-133, 32), (-83, 20)]

private theorem q7F_zneg_044_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-677, 160) (-169, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-169, 40) (-135, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-135, 32) (-337, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-337, 80) (-673, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-673, 160) (-21, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 5) (-671, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-671, 160) (-67, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-67, 16) (-669, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-669, 160) (-167, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-167, 40) (-667, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-667, 160) (-333, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-333, 80) (-133, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_044_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-133, 32) (-83, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_044 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_044_b = true := by
  simp only [q7F_zneg_044_b, cellsOK, q7F_zneg_044_cell0, q7F_zneg_044_cell1, q7F_zneg_044_cell2, q7F_zneg_044_cell3, q7F_zneg_044_cell4, q7F_zneg_044_cell5, q7F_zneg_044_cell6, q7F_zneg_044_cell7, q7F_zneg_044_cell8, q7F_zneg_044_cell9, q7F_zneg_044_cell10, q7F_zneg_044_cell11, q7F_zneg_044_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 585..597 of piece `zneg` (q = 7). -/
def q7F_zneg_045_b : List QF := [
  (-83, 20), (-663, 160), (-331, 80), (-661, 160),
  (-33, 8), (-659, 160), (-329, 80), (-657, 160),
  (-41, 10), (-131, 32), (-327, 80), (-653, 160),
  (-163, 40), (-651, 160)]

private theorem q7F_zneg_045_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-83, 20) (-663, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-663, 160) (-331, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-331, 80) (-661, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-661, 160) (-33, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 8) (-659, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-659, 160) (-329, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-329, 80) (-657, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-657, 160) (-41, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 10) (-131, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-131, 32) (-327, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-327, 80) (-653, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-653, 160) (-163, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_045_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-163, 40) (-651, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_045 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_045_b = true := by
  simp only [q7F_zneg_045_b, cellsOK, q7F_zneg_045_cell0, q7F_zneg_045_cell1, q7F_zneg_045_cell2, q7F_zneg_045_cell3, q7F_zneg_045_cell4, q7F_zneg_045_cell5, q7F_zneg_045_cell6, q7F_zneg_045_cell7, q7F_zneg_045_cell8, q7F_zneg_045_cell9, q7F_zneg_045_cell10, q7F_zneg_045_cell11, q7F_zneg_045_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 598..610 of piece `zneg` (q = 7). -/
def q7F_zneg_046_b : List QF := [
  (-651, 160), (-65, 16), (-649, 160), (-81, 20),
  (-647, 160), (-323, 80), (-129, 32), (-161, 40),
  (-643, 160), (-321, 80), (-641, 160), (-4, 1),
  (-639, 160), (-319, 80)]

private theorem q7F_zneg_046_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-651, 160) (-65, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-65, 16) (-649, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-649, 160) (-81, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-81, 20) (-647, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-647, 160) (-323, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-323, 80) (-129, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-129, 32) (-161, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-161, 40) (-643, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-643, 160) (-321, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-321, 80) (-641, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-641, 160) (-4, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4, 1) (-639, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_046_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-639, 160) (-319, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_046 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_046_b = true := by
  simp only [q7F_zneg_046_b, cellsOK, q7F_zneg_046_cell0, q7F_zneg_046_cell1, q7F_zneg_046_cell2, q7F_zneg_046_cell3, q7F_zneg_046_cell4, q7F_zneg_046_cell5, q7F_zneg_046_cell6, q7F_zneg_046_cell7, q7F_zneg_046_cell8, q7F_zneg_046_cell9, q7F_zneg_046_cell10, q7F_zneg_046_cell11, q7F_zneg_046_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 611..623 of piece `zneg` (q = 7). -/
def q7F_zneg_047_b : List QF := [
  (-319, 80), (-637, 160), (-159, 40), (-127, 32),
  (-317, 80), (-633, 160), (-79, 20), (-631, 160),
  (-63, 16), (-629, 160), (-157, 40), (-627, 160),
  (-313, 80), (-125, 32)]

private theorem q7F_zneg_047_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-319, 80) (-637, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-637, 160) (-159, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-159, 40) (-127, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-127, 32) (-317, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-317, 80) (-633, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-633, 160) (-79, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-79, 20) (-631, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-631, 160) (-63, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-63, 16) (-629, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-629, 160) (-157, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-157, 40) (-627, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-627, 160) (-313, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_047_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-313, 80) (-125, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_047 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_047_b = true := by
  simp only [q7F_zneg_047_b, cellsOK, q7F_zneg_047_cell0, q7F_zneg_047_cell1, q7F_zneg_047_cell2, q7F_zneg_047_cell3, q7F_zneg_047_cell4, q7F_zneg_047_cell5, q7F_zneg_047_cell6, q7F_zneg_047_cell7, q7F_zneg_047_cell8, q7F_zneg_047_cell9, q7F_zneg_047_cell10, q7F_zneg_047_cell11, q7F_zneg_047_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
