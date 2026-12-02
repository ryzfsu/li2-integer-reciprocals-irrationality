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

/-- Breakpoints of cells 1092..1104 of piece `zneg` (q = 7). -/
def q7F_zneg_084_b : List QF := [
  (-157, 160), (-39, 40), (-31, 32), (-77, 80),
  (-153, 160), (-19, 20), (-151, 160), (-15, 16),
  (-149, 160), (-37, 40), (-147, 160), (-73, 80),
  (-29, 32), (-9, 10)]

private theorem q7F_zneg_084_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-157, 160) (-39, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 40) (-31, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 32) (-77, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-77, 80) (-153, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-153, 160) (-19, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-19, 20) (-151, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-151, 160) (-15, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-15, 16) (-149, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-149, 160) (-37, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-37, 40) (-147, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-147, 160) (-73, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-73, 80) (-29, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_084_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 32) (-9, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_084 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_084_b = true := by
  simp only [q7F_zneg_084_b, cellsOK, q7F_zneg_084_cell0, q7F_zneg_084_cell1, q7F_zneg_084_cell2, q7F_zneg_084_cell3, q7F_zneg_084_cell4, q7F_zneg_084_cell5, q7F_zneg_084_cell6, q7F_zneg_084_cell7, q7F_zneg_084_cell8, q7F_zneg_084_cell9, q7F_zneg_084_cell10, q7F_zneg_084_cell11, q7F_zneg_084_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1105..1117 of piece `zneg` (q = 7). -/
def q7F_zneg_085_b : List QF := [
  (-9, 10), (-143, 160), (-71, 80), (-141, 160),
  (-7, 8), (-139, 160), (-69, 80), (-137, 160),
  (-17, 20), (-27, 32), (-67, 80), (-267, 320),
  (-133, 160), (-53, 64)]

private theorem q7F_zneg_085_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-9, 10) (-143, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-143, 160) (-71, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-71, 80) (-141, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-141, 160) (-7, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-7, 8) (-139, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-139, 160) (-69, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-69, 80) (-137, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-137, 160) (-17, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17, 20) (-27, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 32) (-67, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-67, 80) (-267, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-267, 320) (-133, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_085_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-133, 160) (-53, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_085 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_085_b = true := by
  simp only [q7F_zneg_085_b, cellsOK, q7F_zneg_085_cell0, q7F_zneg_085_cell1, q7F_zneg_085_cell2, q7F_zneg_085_cell3, q7F_zneg_085_cell4, q7F_zneg_085_cell5, q7F_zneg_085_cell6, q7F_zneg_085_cell7, q7F_zneg_085_cell8, q7F_zneg_085_cell9, q7F_zneg_085_cell10, q7F_zneg_085_cell11, q7F_zneg_085_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1118..1130 of piece `zneg` (q = 7). -/
def q7F_zneg_086_b : List QF := [
  (-53, 64), (-33, 40), (-263, 320), (-131, 160),
  (-261, 320), (-13, 16), (-259, 320), (-129, 160),
  (-257, 320), (-4, 5), (-51, 64), (-127, 160),
  (-253, 320), (-63, 80)]

private theorem q7F_zneg_086_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 64) (-33, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 40) (-263, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-263, 320) (-131, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-131, 160) (-261, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-261, 320) (-13, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 16) (-259, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-259, 320) (-129, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-129, 160) (-257, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-257, 320) (-4, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4, 5) (-51, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 64) (-127, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-127, 160) (-253, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_086_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-253, 320) (-63, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_086 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_086_b = true := by
  simp only [q7F_zneg_086_b, cellsOK, q7F_zneg_086_cell0, q7F_zneg_086_cell1, q7F_zneg_086_cell2, q7F_zneg_086_cell3, q7F_zneg_086_cell4, q7F_zneg_086_cell5, q7F_zneg_086_cell6, q7F_zneg_086_cell7, q7F_zneg_086_cell8, q7F_zneg_086_cell9, q7F_zneg_086_cell10, q7F_zneg_086_cell11, q7F_zneg_086_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1131..1143 of piece `zneg` (q = 7). -/
def q7F_zneg_087_b : List QF := [
  (-63, 80), (-251, 320), (-25, 32), (-249, 320),
  (-31, 40), (-247, 320), (-123, 160), (-49, 64),
  (-61, 80), (-243, 320), (-121, 160), (-241, 320),
  (-3, 4), (-239, 320)]

private theorem q7F_zneg_087_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-63, 80) (-251, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-251, 320) (-25, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-25, 32) (-249, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-249, 320) (-31, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 40) (-247, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-247, 320) (-123, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-123, 160) (-49, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 64) (-61, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-61, 80) (-243, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-243, 320) (-121, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-121, 160) (-241, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-241, 320) (-3, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_087_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-3, 4) (-239, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_087 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_087_b = true := by
  simp only [q7F_zneg_087_b, cellsOK, q7F_zneg_087_cell0, q7F_zneg_087_cell1, q7F_zneg_087_cell2, q7F_zneg_087_cell3, q7F_zneg_087_cell4, q7F_zneg_087_cell5, q7F_zneg_087_cell6, q7F_zneg_087_cell7, q7F_zneg_087_cell8, q7F_zneg_087_cell9, q7F_zneg_087_cell10, q7F_zneg_087_cell11, q7F_zneg_087_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1144..1156 of piece `zneg` (q = 7). -/
def q7F_zneg_088_b : List QF := [
  (-239, 320), (-119, 160), (-237, 320), (-59, 80),
  (-47, 64), (-117, 160), (-233, 320), (-29, 40),
  (-231, 320), (-23, 32), (-229, 320), (-57, 80),
  (-227, 320), (-113, 160)]

private theorem q7F_zneg_088_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-239, 320) (-119, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-119, 160) (-237, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-237, 320) (-59, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-59, 80) (-47, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 64) (-117, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-117, 160) (-233, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-233, 320) (-29, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 40) (-231, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-231, 320) (-23, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 32) (-229, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-229, 320) (-57, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-57, 80) (-227, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_088_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-227, 320) (-113, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_088 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_088_b = true := by
  simp only [q7F_zneg_088_b, cellsOK, q7F_zneg_088_cell0, q7F_zneg_088_cell1, q7F_zneg_088_cell2, q7F_zneg_088_cell3, q7F_zneg_088_cell4, q7F_zneg_088_cell5, q7F_zneg_088_cell6, q7F_zneg_088_cell7, q7F_zneg_088_cell8, q7F_zneg_088_cell9, q7F_zneg_088_cell10, q7F_zneg_088_cell11, q7F_zneg_088_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1157..1169 of piece `zneg` (q = 7). -/
def q7F_zneg_089_b : List QF := [
  (-113, 160), (-45, 64), (-7, 10), (-223, 320),
  (-111, 160), (-221, 320), (-11, 16), (-219, 320),
  (-109, 160), (-217, 320), (-27, 40), (-43, 64),
  (-107, 160), (-213, 320)]

private theorem q7F_zneg_089_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-113, 160) (-45, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-45, 64) (-7, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-7, 10) (-223, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-223, 320) (-111, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-111, 160) (-221, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-221, 320) (-11, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-11, 16) (-219, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-219, 320) (-109, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-109, 160) (-217, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-217, 320) (-27, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 40) (-43, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 64) (-107, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_089_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-107, 160) (-213, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_089 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_089_b = true := by
  simp only [q7F_zneg_089_b, cellsOK, q7F_zneg_089_cell0, q7F_zneg_089_cell1, q7F_zneg_089_cell2, q7F_zneg_089_cell3, q7F_zneg_089_cell4, q7F_zneg_089_cell5, q7F_zneg_089_cell6, q7F_zneg_089_cell7, q7F_zneg_089_cell8, q7F_zneg_089_cell9, q7F_zneg_089_cell10, q7F_zneg_089_cell11, q7F_zneg_089_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
