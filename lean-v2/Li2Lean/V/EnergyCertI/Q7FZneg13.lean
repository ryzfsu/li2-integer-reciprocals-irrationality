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

/-- Breakpoints of cells 1014..1026 of piece `zneg` (q = 7). -/
def q7F_zneg_078_b : List QF := [
  (-47, 32), (-117, 80), (-233, 160), (-29, 20),
  (-231, 160), (-23, 16), (-229, 160), (-57, 40),
  (-227, 160), (-113, 80), (-45, 32), (-7, 5),
  (-223, 160), (-111, 80)]

private theorem q7F_zneg_078_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 32) (-117, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-117, 80) (-233, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-233, 160) (-29, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 20) (-231, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-231, 160) (-23, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 16) (-229, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-229, 160) (-57, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-57, 40) (-227, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-227, 160) (-113, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-113, 80) (-45, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-45, 32) (-7, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-7, 5) (-223, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_078_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-223, 160) (-111, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_078 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_078_b = true := by
  simp only [q7F_zneg_078_b, cellsOK, q7F_zneg_078_cell0, q7F_zneg_078_cell1, q7F_zneg_078_cell2, q7F_zneg_078_cell3, q7F_zneg_078_cell4, q7F_zneg_078_cell5, q7F_zneg_078_cell6, q7F_zneg_078_cell7, q7F_zneg_078_cell8, q7F_zneg_078_cell9, q7F_zneg_078_cell10, q7F_zneg_078_cell11, q7F_zneg_078_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1027..1039 of piece `zneg` (q = 7). -/
def q7F_zneg_079_b : List QF := [
  (-111, 80), (-221, 160), (-11, 8), (-219, 160),
  (-109, 80), (-217, 160), (-27, 20), (-43, 32),
  (-107, 80), (-213, 160), (-53, 40), (-211, 160),
  (-21, 16), (-209, 160)]

private theorem q7F_zneg_079_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-111, 80) (-221, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-221, 160) (-11, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-11, 8) (-219, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-219, 160) (-109, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-109, 80) (-217, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-217, 160) (-27, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 20) (-43, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 32) (-107, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-107, 80) (-213, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-213, 160) (-53, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 40) (-211, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-211, 160) (-21, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_079_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 16) (-209, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_079 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_079_b = true := by
  simp only [q7F_zneg_079_b, cellsOK, q7F_zneg_079_cell0, q7F_zneg_079_cell1, q7F_zneg_079_cell2, q7F_zneg_079_cell3, q7F_zneg_079_cell4, q7F_zneg_079_cell5, q7F_zneg_079_cell6, q7F_zneg_079_cell7, q7F_zneg_079_cell8, q7F_zneg_079_cell9, q7F_zneg_079_cell10, q7F_zneg_079_cell11, q7F_zneg_079_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1040..1052 of piece `zneg` (q = 7). -/
def q7F_zneg_080_b : List QF := [
  (-209, 160), (-13, 10), (-207, 160), (-103, 80),
  (-41, 32), (-51, 40), (-203, 160), (-101, 80),
  (-201, 160), (-5, 4), (-199, 160), (-99, 80),
  (-197, 160), (-49, 40)]

private theorem q7F_zneg_080_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-209, 160) (-13, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 10) (-207, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-207, 160) (-103, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-103, 80) (-41, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 32) (-51, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 40) (-203, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-203, 160) (-101, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-101, 80) (-201, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-201, 160) (-5, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-5, 4) (-199, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-199, 160) (-99, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-99, 80) (-197, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_080_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-197, 160) (-49, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_080 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_080_b = true := by
  simp only [q7F_zneg_080_b, cellsOK, q7F_zneg_080_cell0, q7F_zneg_080_cell1, q7F_zneg_080_cell2, q7F_zneg_080_cell3, q7F_zneg_080_cell4, q7F_zneg_080_cell5, q7F_zneg_080_cell6, q7F_zneg_080_cell7, q7F_zneg_080_cell8, q7F_zneg_080_cell9, q7F_zneg_080_cell10, q7F_zneg_080_cell11, q7F_zneg_080_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1053..1065 of piece `zneg` (q = 7). -/
def q7F_zneg_081_b : List QF := [
  (-49, 40), (-39, 32), (-97, 80), (-193, 160),
  (-6, 5), (-191, 160), (-19, 16), (-189, 160),
  (-47, 40), (-187, 160), (-93, 80), (-37, 32),
  (-23, 20), (-183, 160)]

private theorem q7F_zneg_081_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 40) (-39, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 32) (-97, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-97, 80) (-193, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-193, 160) (-6, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-6, 5) (-191, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-191, 160) (-19, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-19, 16) (-189, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-189, 160) (-47, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 40) (-187, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-187, 160) (-93, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-93, 80) (-37, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-37, 32) (-23, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_081_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 20) (-183, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_081 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_081_b = true := by
  simp only [q7F_zneg_081_b, cellsOK, q7F_zneg_081_cell0, q7F_zneg_081_cell1, q7F_zneg_081_cell2, q7F_zneg_081_cell3, q7F_zneg_081_cell4, q7F_zneg_081_cell5, q7F_zneg_081_cell6, q7F_zneg_081_cell7, q7F_zneg_081_cell8, q7F_zneg_081_cell9, q7F_zneg_081_cell10, q7F_zneg_081_cell11, q7F_zneg_081_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1066..1078 of piece `zneg` (q = 7). -/
def q7F_zneg_082_b : List QF := [
  (-183, 160), (-91, 80), (-181, 160), (-9, 8),
  (-179, 160), (-89, 80), (-177, 160), (-11, 10),
  (-35, 32), (-87, 80), (-173, 160), (-43, 40),
  (-171, 160), (-17, 16)]

private theorem q7F_zneg_082_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-183, 160) (-91, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-91, 80) (-181, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-181, 160) (-9, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-9, 8) (-179, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-179, 160) (-89, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-89, 80) (-177, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-177, 160) (-11, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-11, 10) (-35, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-35, 32) (-87, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-87, 80) (-173, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-173, 160) (-43, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 40) (-171, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_082_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-171, 160) (-17, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_082 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_082_b = true := by
  simp only [q7F_zneg_082_b, cellsOK, q7F_zneg_082_cell0, q7F_zneg_082_cell1, q7F_zneg_082_cell2, q7F_zneg_082_cell3, q7F_zneg_082_cell4, q7F_zneg_082_cell5, q7F_zneg_082_cell6, q7F_zneg_082_cell7, q7F_zneg_082_cell8, q7F_zneg_082_cell9, q7F_zneg_082_cell10, q7F_zneg_082_cell11, q7F_zneg_082_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1079..1091 of piece `zneg` (q = 7). -/
def q7F_zneg_083_b : List QF := [
  (-17, 16), (-169, 160), (-21, 20), (-167, 160),
  (-83, 80), (-33, 32), (-41, 40), (-163, 160),
  (-81, 80), (-161, 160), (-1, 1), (-159, 160),
  (-79, 80), (-157, 160)]

private theorem q7F_zneg_083_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17, 16) (-169, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-169, 160) (-21, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 20) (-167, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-167, 160) (-83, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-83, 80) (-33, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 32) (-41, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 40) (-163, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-163, 160) (-81, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-81, 80) (-161, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-161, 160) (-1, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1, 1) (-159, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-159, 160) (-79, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_083_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-79, 80) (-157, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_083 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_083_b = true := by
  simp only [q7F_zneg_083_b, cellsOK, q7F_zneg_083_cell0, q7F_zneg_083_cell1, q7F_zneg_083_cell2, q7F_zneg_083_cell3, q7F_zneg_083_cell4, q7F_zneg_083_cell5, q7F_zneg_083_cell6, q7F_zneg_083_cell7, q7F_zneg_083_cell8, q7F_zneg_083_cell9, q7F_zneg_083_cell10, q7F_zneg_083_cell11, q7F_zneg_083_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
