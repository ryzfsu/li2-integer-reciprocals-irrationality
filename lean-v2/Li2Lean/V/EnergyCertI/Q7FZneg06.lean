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

/-- Breakpoints of cells 468..480 of piece `zneg` (q = 7). -/
def q7F_zneg_036_b : List QF := [
  (-781, 160), (-39, 8), (-779, 160), (-389, 80),
  (-777, 160), (-97, 20), (-155, 32), (-387, 80),
  (-773, 160), (-193, 40), (-771, 160), (-77, 16),
  (-769, 160), (-24, 5)]

private theorem q7F_zneg_036_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-781, 160) (-39, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 8) (-779, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-779, 160) (-389, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-389, 80) (-777, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-777, 160) (-97, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-97, 20) (-155, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-155, 32) (-387, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-387, 80) (-773, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-773, 160) (-193, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-193, 40) (-771, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-771, 160) (-77, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-77, 16) (-769, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_036_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-769, 160) (-24, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_036 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_036_b = true := by
  simp only [q7F_zneg_036_b, cellsOK, q7F_zneg_036_cell0, q7F_zneg_036_cell1, q7F_zneg_036_cell2, q7F_zneg_036_cell3, q7F_zneg_036_cell4, q7F_zneg_036_cell5, q7F_zneg_036_cell6, q7F_zneg_036_cell7, q7F_zneg_036_cell8, q7F_zneg_036_cell9, q7F_zneg_036_cell10, q7F_zneg_036_cell11, q7F_zneg_036_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 481..493 of piece `zneg` (q = 7). -/
def q7F_zneg_037_b : List QF := [
  (-24, 5), (-767, 160), (-383, 80), (-153, 32),
  (-191, 40), (-763, 160), (-381, 80), (-761, 160),
  (-19, 4), (-759, 160), (-379, 80), (-757, 160),
  (-189, 40), (-151, 32)]

private theorem q7F_zneg_037_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-24, 5) (-767, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-767, 160) (-383, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-383, 80) (-153, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-153, 32) (-191, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-191, 40) (-763, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-763, 160) (-381, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-381, 80) (-761, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-761, 160) (-19, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-19, 4) (-759, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-759, 160) (-379, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-379, 80) (-757, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-757, 160) (-189, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_037_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-189, 40) (-151, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_037 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_037_b = true := by
  simp only [q7F_zneg_037_b, cellsOK, q7F_zneg_037_cell0, q7F_zneg_037_cell1, q7F_zneg_037_cell2, q7F_zneg_037_cell3, q7F_zneg_037_cell4, q7F_zneg_037_cell5, q7F_zneg_037_cell6, q7F_zneg_037_cell7, q7F_zneg_037_cell8, q7F_zneg_037_cell9, q7F_zneg_037_cell10, q7F_zneg_037_cell11, q7F_zneg_037_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 494..506 of piece `zneg` (q = 7). -/
def q7F_zneg_038_b : List QF := [
  (-151, 32), (-377, 80), (-753, 160), (-47, 10),
  (-751, 160), (-75, 16), (-749, 160), (-187, 40),
  (-747, 160), (-373, 80), (-149, 32), (-93, 20),
  (-743, 160), (-371, 80)]

private theorem q7F_zneg_038_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-151, 32) (-377, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-377, 80) (-753, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-753, 160) (-47, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 10) (-751, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-751, 160) (-75, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-75, 16) (-749, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-749, 160) (-187, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-187, 40) (-747, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-747, 160) (-373, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-373, 80) (-149, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-149, 32) (-93, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-93, 20) (-743, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_038_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-743, 160) (-371, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_038 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_038_b = true := by
  simp only [q7F_zneg_038_b, cellsOK, q7F_zneg_038_cell0, q7F_zneg_038_cell1, q7F_zneg_038_cell2, q7F_zneg_038_cell3, q7F_zneg_038_cell4, q7F_zneg_038_cell5, q7F_zneg_038_cell6, q7F_zneg_038_cell7, q7F_zneg_038_cell8, q7F_zneg_038_cell9, q7F_zneg_038_cell10, q7F_zneg_038_cell11, q7F_zneg_038_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 507..519 of piece `zneg` (q = 7). -/
def q7F_zneg_039_b : List QF := [
  (-371, 80), (-741, 160), (-37, 8), (-739, 160),
  (-369, 80), (-737, 160), (-23, 5), (-147, 32),
  (-367, 80), (-733, 160), (-183, 40), (-731, 160),
  (-73, 16), (-729, 160)]

private theorem q7F_zneg_039_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-371, 80) (-741, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-741, 160) (-37, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-37, 8) (-739, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-739, 160) (-369, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-369, 80) (-737, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-737, 160) (-23, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 5) (-147, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-147, 32) (-367, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-367, 80) (-733, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-733, 160) (-183, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-183, 40) (-731, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-731, 160) (-73, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_039_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-73, 16) (-729, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_039 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_039_b = true := by
  simp only [q7F_zneg_039_b, cellsOK, q7F_zneg_039_cell0, q7F_zneg_039_cell1, q7F_zneg_039_cell2, q7F_zneg_039_cell3, q7F_zneg_039_cell4, q7F_zneg_039_cell5, q7F_zneg_039_cell6, q7F_zneg_039_cell7, q7F_zneg_039_cell8, q7F_zneg_039_cell9, q7F_zneg_039_cell10, q7F_zneg_039_cell11, q7F_zneg_039_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 520..532 of piece `zneg` (q = 7). -/
def q7F_zneg_040_b : List QF := [
  (-729, 160), (-91, 20), (-727, 160), (-363, 80),
  (-145, 32), (-181, 40), (-723, 160), (-361, 80),
  (-721, 160), (-9, 2), (-719, 160), (-359, 80),
  (-717, 160), (-179, 40)]

private theorem q7F_zneg_040_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-729, 160) (-91, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-91, 20) (-727, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-727, 160) (-363, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-363, 80) (-145, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-145, 32) (-181, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-181, 40) (-723, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-723, 160) (-361, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-361, 80) (-721, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-721, 160) (-9, 2)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-9, 2) (-719, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-719, 160) (-359, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-359, 80) (-717, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_040_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-717, 160) (-179, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_040 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_040_b = true := by
  simp only [q7F_zneg_040_b, cellsOK, q7F_zneg_040_cell0, q7F_zneg_040_cell1, q7F_zneg_040_cell2, q7F_zneg_040_cell3, q7F_zneg_040_cell4, q7F_zneg_040_cell5, q7F_zneg_040_cell6, q7F_zneg_040_cell7, q7F_zneg_040_cell8, q7F_zneg_040_cell9, q7F_zneg_040_cell10, q7F_zneg_040_cell11, q7F_zneg_040_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 533..545 of piece `zneg` (q = 7). -/
def q7F_zneg_041_b : List QF := [
  (-179, 40), (-143, 32), (-357, 80), (-713, 160),
  (-89, 20), (-711, 160), (-71, 16), (-709, 160),
  (-177, 40), (-707, 160), (-353, 80), (-141, 32),
  (-22, 5), (-703, 160)]

private theorem q7F_zneg_041_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-179, 40) (-143, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-143, 32) (-357, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-357, 80) (-713, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-713, 160) (-89, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-89, 20) (-711, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-711, 160) (-71, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-71, 16) (-709, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-709, 160) (-177, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-177, 40) (-707, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-707, 160) (-353, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-353, 80) (-141, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-141, 32) (-22, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_041_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-22, 5) (-703, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_041 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_041_b = true := by
  simp only [q7F_zneg_041_b, cellsOK, q7F_zneg_041_cell0, q7F_zneg_041_cell1, q7F_zneg_041_cell2, q7F_zneg_041_cell3, q7F_zneg_041_cell4, q7F_zneg_041_cell5, q7F_zneg_041_cell6, q7F_zneg_041_cell7, q7F_zneg_041_cell8, q7F_zneg_041_cell9, q7F_zneg_041_cell10, q7F_zneg_041_cell11, q7F_zneg_041_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
