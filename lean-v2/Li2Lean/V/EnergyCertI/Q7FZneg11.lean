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

/-- Breakpoints of cells 858..870 of piece `zneg` (q = 7). -/
def q7F_zneg_066_b : List QF := [
  (-391, 160), (-39, 16), (-389, 160), (-97, 40),
  (-387, 160), (-193, 80), (-77, 32), (-12, 5),
  (-383, 160), (-191, 80), (-381, 160), (-19, 8),
  (-379, 160), (-189, 80)]

private theorem q7F_zneg_066_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-391, 160) (-39, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 16) (-389, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-389, 160) (-97, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-97, 40) (-387, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-387, 160) (-193, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-193, 80) (-77, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-77, 32) (-12, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-12, 5) (-383, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-383, 160) (-191, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-191, 80) (-381, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-381, 160) (-19, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-19, 8) (-379, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_066_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-379, 160) (-189, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_066 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_066_b = true := by
  simp only [q7F_zneg_066_b, cellsOK, q7F_zneg_066_cell0, q7F_zneg_066_cell1, q7F_zneg_066_cell2, q7F_zneg_066_cell3, q7F_zneg_066_cell4, q7F_zneg_066_cell5, q7F_zneg_066_cell6, q7F_zneg_066_cell7, q7F_zneg_066_cell8, q7F_zneg_066_cell9, q7F_zneg_066_cell10, q7F_zneg_066_cell11, q7F_zneg_066_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 871..883 of piece `zneg` (q = 7). -/
def q7F_zneg_067_b : List QF := [
  (-189, 80), (-377, 160), (-47, 20), (-75, 32),
  (-187, 80), (-373, 160), (-93, 40), (-371, 160),
  (-37, 16), (-369, 160), (-23, 10), (-367, 160),
  (-183, 80), (-73, 32)]

private theorem q7F_zneg_067_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-189, 80) (-377, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-377, 160) (-47, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 20) (-75, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-75, 32) (-187, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-187, 80) (-373, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-373, 160) (-93, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-93, 40) (-371, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-371, 160) (-37, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-37, 16) (-369, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-369, 160) (-23, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 10) (-367, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-367, 160) (-183, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_067_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-183, 80) (-73, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_067 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_067_b = true := by
  simp only [q7F_zneg_067_b, cellsOK, q7F_zneg_067_cell0, q7F_zneg_067_cell1, q7F_zneg_067_cell2, q7F_zneg_067_cell3, q7F_zneg_067_cell4, q7F_zneg_067_cell5, q7F_zneg_067_cell6, q7F_zneg_067_cell7, q7F_zneg_067_cell8, q7F_zneg_067_cell9, q7F_zneg_067_cell10, q7F_zneg_067_cell11, q7F_zneg_067_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 884..896 of piece `zneg` (q = 7). -/
def q7F_zneg_068_b : List QF := [
  (-73, 32), (-91, 40), (-363, 160), (-181, 80),
  (-361, 160), (-9, 4), (-359, 160), (-179, 80),
  (-357, 160), (-89, 40), (-71, 32), (-177, 80),
  (-353, 160), (-11, 5)]

private theorem q7F_zneg_068_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-73, 32) (-91, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-91, 40) (-363, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-363, 160) (-181, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-181, 80) (-361, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-361, 160) (-9, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-9, 4) (-359, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-359, 160) (-179, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-179, 80) (-357, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-357, 160) (-89, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-89, 40) (-71, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-71, 32) (-177, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-177, 80) (-353, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_068_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-353, 160) (-11, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_068 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_068_b = true := by
  simp only [q7F_zneg_068_b, cellsOK, q7F_zneg_068_cell0, q7F_zneg_068_cell1, q7F_zneg_068_cell2, q7F_zneg_068_cell3, q7F_zneg_068_cell4, q7F_zneg_068_cell5, q7F_zneg_068_cell6, q7F_zneg_068_cell7, q7F_zneg_068_cell8, q7F_zneg_068_cell9, q7F_zneg_068_cell10, q7F_zneg_068_cell11, q7F_zneg_068_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 897..909 of piece `zneg` (q = 7). -/
def q7F_zneg_069_b : List QF := [
  (-11, 5), (-351, 160), (-35, 16), (-349, 160),
  (-87, 40), (-347, 160), (-173, 80), (-69, 32),
  (-43, 20), (-343, 160), (-171, 80), (-341, 160),
  (-17, 8), (-339, 160)]

private theorem q7F_zneg_069_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-11, 5) (-351, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-351, 160) (-35, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-35, 16) (-349, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-349, 160) (-87, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-87, 40) (-347, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-347, 160) (-173, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-173, 80) (-69, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-69, 32) (-43, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 20) (-343, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-343, 160) (-171, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-171, 80) (-341, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-341, 160) (-17, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_069_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17, 8) (-339, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_069 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_069_b = true := by
  simp only [q7F_zneg_069_b, cellsOK, q7F_zneg_069_cell0, q7F_zneg_069_cell1, q7F_zneg_069_cell2, q7F_zneg_069_cell3, q7F_zneg_069_cell4, q7F_zneg_069_cell5, q7F_zneg_069_cell6, q7F_zneg_069_cell7, q7F_zneg_069_cell8, q7F_zneg_069_cell9, q7F_zneg_069_cell10, q7F_zneg_069_cell11, q7F_zneg_069_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 910..922 of piece `zneg` (q = 7). -/
def q7F_zneg_070_b : List QF := [
  (-339, 160), (-169, 80), (-337, 160), (-21, 10),
  (-67, 32), (-167, 80), (-333, 160), (-83, 40),
  (-331, 160), (-33, 16), (-329, 160), (-41, 20),
  (-327, 160), (-163, 80)]

private theorem q7F_zneg_070_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-339, 160) (-169, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-169, 80) (-337, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-337, 160) (-21, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 10) (-67, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-67, 32) (-167, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-167, 80) (-333, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-333, 160) (-83, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-83, 40) (-331, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-331, 160) (-33, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 16) (-329, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-329, 160) (-41, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 20) (-327, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_070_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-327, 160) (-163, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_070 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_070_b = true := by
  simp only [q7F_zneg_070_b, cellsOK, q7F_zneg_070_cell0, q7F_zneg_070_cell1, q7F_zneg_070_cell2, q7F_zneg_070_cell3, q7F_zneg_070_cell4, q7F_zneg_070_cell5, q7F_zneg_070_cell6, q7F_zneg_070_cell7, q7F_zneg_070_cell8, q7F_zneg_070_cell9, q7F_zneg_070_cell10, q7F_zneg_070_cell11, q7F_zneg_070_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 923..935 of piece `zneg` (q = 7). -/
def q7F_zneg_071_b : List QF := [
  (-163, 80), (-65, 32), (-81, 40), (-323, 160),
  (-161, 80), (-321, 160), (-2, 1), (-319, 160),
  (-159, 80), (-317, 160), (-79, 40), (-63, 32),
  (-157, 80), (-313, 160)]

private theorem q7F_zneg_071_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-163, 80) (-65, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-65, 32) (-81, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-81, 40) (-323, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-323, 160) (-161, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-161, 80) (-321, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-321, 160) (-2, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2, 1) (-319, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-319, 160) (-159, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-159, 80) (-317, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-317, 160) (-79, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-79, 40) (-63, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-63, 32) (-157, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_071_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-157, 80) (-313, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_071 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_071_b = true := by
  simp only [q7F_zneg_071_b, cellsOK, q7F_zneg_071_cell0, q7F_zneg_071_cell1, q7F_zneg_071_cell2, q7F_zneg_071_cell3, q7F_zneg_071_cell4, q7F_zneg_071_cell5, q7F_zneg_071_cell6, q7F_zneg_071_cell7, q7F_zneg_071_cell8, q7F_zneg_071_cell9, q7F_zneg_071_cell10, q7F_zneg_071_cell11, q7F_zneg_071_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
