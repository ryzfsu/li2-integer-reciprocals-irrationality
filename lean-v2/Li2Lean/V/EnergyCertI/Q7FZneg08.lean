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

/-- Breakpoints of cells 624..636 of piece `zneg` (q = 7). -/
def q7F_zneg_048_b : List QF := [
  (-125, 32), (-39, 10), (-623, 160), (-311, 80),
  (-621, 160), (-31, 8), (-619, 160), (-309, 80),
  (-617, 160), (-77, 20), (-123, 32), (-307, 80),
  (-613, 160), (-153, 40)]

private theorem q7F_zneg_048_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-125, 32) (-39, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 10) (-623, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-623, 160) (-311, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-311, 80) (-621, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-621, 160) (-31, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 8) (-619, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-619, 160) (-309, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-309, 80) (-617, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-617, 160) (-77, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-77, 20) (-123, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-123, 32) (-307, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-307, 80) (-613, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_048_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-613, 160) (-153, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_048 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_048_b = true := by
  simp only [q7F_zneg_048_b, cellsOK, q7F_zneg_048_cell0, q7F_zneg_048_cell1, q7F_zneg_048_cell2, q7F_zneg_048_cell3, q7F_zneg_048_cell4, q7F_zneg_048_cell5, q7F_zneg_048_cell6, q7F_zneg_048_cell7, q7F_zneg_048_cell8, q7F_zneg_048_cell9, q7F_zneg_048_cell10, q7F_zneg_048_cell11, q7F_zneg_048_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 637..649 of piece `zneg` (q = 7). -/
def q7F_zneg_049_b : List QF := [
  (-153, 40), (-611, 160), (-61, 16), (-609, 160),
  (-19, 5), (-607, 160), (-303, 80), (-121, 32),
  (-151, 40), (-603, 160), (-301, 80), (-601, 160),
  (-15, 4), (-599, 160)]

private theorem q7F_zneg_049_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-153, 40) (-611, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-611, 160) (-61, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-61, 16) (-609, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-609, 160) (-19, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-19, 5) (-607, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-607, 160) (-303, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-303, 80) (-121, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-121, 32) (-151, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-151, 40) (-603, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-603, 160) (-301, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-301, 80) (-601, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-601, 160) (-15, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_049_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-15, 4) (-599, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_049 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_049_b = true := by
  simp only [q7F_zneg_049_b, cellsOK, q7F_zneg_049_cell0, q7F_zneg_049_cell1, q7F_zneg_049_cell2, q7F_zneg_049_cell3, q7F_zneg_049_cell4, q7F_zneg_049_cell5, q7F_zneg_049_cell6, q7F_zneg_049_cell7, q7F_zneg_049_cell8, q7F_zneg_049_cell9, q7F_zneg_049_cell10, q7F_zneg_049_cell11, q7F_zneg_049_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 650..662 of piece `zneg` (q = 7). -/
def q7F_zneg_050_b : List QF := [
  (-599, 160), (-299, 80), (-597, 160), (-149, 40),
  (-119, 32), (-297, 80), (-593, 160), (-37, 10),
  (-591, 160), (-59, 16), (-589, 160), (-147, 40),
  (-587, 160), (-293, 80)]

private theorem q7F_zneg_050_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-599, 160) (-299, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-299, 80) (-597, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-597, 160) (-149, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-149, 40) (-119, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-119, 32) (-297, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-297, 80) (-593, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-593, 160) (-37, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-37, 10) (-591, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-591, 160) (-59, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-59, 16) (-589, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-589, 160) (-147, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-147, 40) (-587, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_050_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-587, 160) (-293, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_050 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_050_b = true := by
  simp only [q7F_zneg_050_b, cellsOK, q7F_zneg_050_cell0, q7F_zneg_050_cell1, q7F_zneg_050_cell2, q7F_zneg_050_cell3, q7F_zneg_050_cell4, q7F_zneg_050_cell5, q7F_zneg_050_cell6, q7F_zneg_050_cell7, q7F_zneg_050_cell8, q7F_zneg_050_cell9, q7F_zneg_050_cell10, q7F_zneg_050_cell11, q7F_zneg_050_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 663..675 of piece `zneg` (q = 7). -/
def q7F_zneg_051_b : List QF := [
  (-293, 80), (-117, 32), (-73, 20), (-583, 160),
  (-291, 80), (-581, 160), (-29, 8), (-579, 160),
  (-289, 80), (-577, 160), (-18, 5), (-115, 32),
  (-287, 80), (-573, 160)]

private theorem q7F_zneg_051_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-293, 80) (-117, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-117, 32) (-73, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-73, 20) (-583, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-583, 160) (-291, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-291, 80) (-581, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-581, 160) (-29, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 8) (-579, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-579, 160) (-289, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-289, 80) (-577, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-577, 160) (-18, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-18, 5) (-115, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-115, 32) (-287, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_051_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-287, 80) (-573, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_051 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_051_b = true := by
  simp only [q7F_zneg_051_b, cellsOK, q7F_zneg_051_cell0, q7F_zneg_051_cell1, q7F_zneg_051_cell2, q7F_zneg_051_cell3, q7F_zneg_051_cell4, q7F_zneg_051_cell5, q7F_zneg_051_cell6, q7F_zneg_051_cell7, q7F_zneg_051_cell8, q7F_zneg_051_cell9, q7F_zneg_051_cell10, q7F_zneg_051_cell11, q7F_zneg_051_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 676..688 of piece `zneg` (q = 7). -/
def q7F_zneg_052_b : List QF := [
  (-573, 160), (-143, 40), (-571, 160), (-57, 16),
  (-569, 160), (-71, 20), (-567, 160), (-283, 80),
  (-113, 32), (-141, 40), (-563, 160), (-281, 80),
  (-561, 160), (-7, 2)]

private theorem q7F_zneg_052_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-573, 160) (-143, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-143, 40) (-571, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-571, 160) (-57, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-57, 16) (-569, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-569, 160) (-71, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-71, 20) (-567, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-567, 160) (-283, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-283, 80) (-113, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-113, 32) (-141, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-141, 40) (-563, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-563, 160) (-281, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-281, 80) (-561, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_052_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-561, 160) (-7, 2)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_052 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_052_b = true := by
  simp only [q7F_zneg_052_b, cellsOK, q7F_zneg_052_cell0, q7F_zneg_052_cell1, q7F_zneg_052_cell2, q7F_zneg_052_cell3, q7F_zneg_052_cell4, q7F_zneg_052_cell5, q7F_zneg_052_cell6, q7F_zneg_052_cell7, q7F_zneg_052_cell8, q7F_zneg_052_cell9, q7F_zneg_052_cell10, q7F_zneg_052_cell11, q7F_zneg_052_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 689..701 of piece `zneg` (q = 7). -/
def q7F_zneg_053_b : List QF := [
  (-7, 2), (-559, 160), (-279, 80), (-557, 160),
  (-139, 40), (-111, 32), (-277, 80), (-553, 160),
  (-69, 20), (-551, 160), (-55, 16), (-549, 160),
  (-137, 40), (-547, 160)]

private theorem q7F_zneg_053_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-7, 2) (-559, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-559, 160) (-279, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-279, 80) (-557, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-557, 160) (-139, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-139, 40) (-111, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-111, 32) (-277, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-277, 80) (-553, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-553, 160) (-69, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-69, 20) (-551, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-551, 160) (-55, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-55, 16) (-549, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-549, 160) (-137, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_053_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-137, 40) (-547, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_053 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_053_b = true := by
  simp only [q7F_zneg_053_b, cellsOK, q7F_zneg_053_cell0, q7F_zneg_053_cell1, q7F_zneg_053_cell2, q7F_zneg_053_cell3, q7F_zneg_053_cell4, q7F_zneg_053_cell5, q7F_zneg_053_cell6, q7F_zneg_053_cell7, q7F_zneg_053_cell8, q7F_zneg_053_cell9, q7F_zneg_053_cell10, q7F_zneg_053_cell11, q7F_zneg_053_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
