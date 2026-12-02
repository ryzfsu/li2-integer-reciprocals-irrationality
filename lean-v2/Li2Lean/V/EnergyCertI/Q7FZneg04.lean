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

/-- Breakpoints of cells 312..324 of piece `zneg` (q = 7). -/
def q7F_zneg_024_b : List QF := [
  (-937, 160), (-117, 20), (-187, 32), (-467, 80),
  (-933, 160), (-233, 40), (-931, 160), (-93, 16),
  (-929, 160), (-29, 5), (-927, 160), (-463, 80),
  (-185, 32), (-231, 40)]

private theorem q7F_zneg_024_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-937, 160) (-117, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-117, 20) (-187, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-187, 32) (-467, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-467, 80) (-933, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-933, 160) (-233, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-233, 40) (-931, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-931, 160) (-93, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-93, 16) (-929, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-929, 160) (-29, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 5) (-927, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-927, 160) (-463, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-463, 80) (-185, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_024_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-185, 32) (-231, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_024 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_024_b = true := by
  simp only [q7F_zneg_024_b, cellsOK, q7F_zneg_024_cell0, q7F_zneg_024_cell1, q7F_zneg_024_cell2, q7F_zneg_024_cell3, q7F_zneg_024_cell4, q7F_zneg_024_cell5, q7F_zneg_024_cell6, q7F_zneg_024_cell7, q7F_zneg_024_cell8, q7F_zneg_024_cell9, q7F_zneg_024_cell10, q7F_zneg_024_cell11, q7F_zneg_024_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 325..337 of piece `zneg` (q = 7). -/
def q7F_zneg_025_b : List QF := [
  (-231, 40), (-923, 160), (-461, 80), (-921, 160),
  (-23, 4), (-919, 160), (-459, 80), (-917, 160),
  (-229, 40), (-183, 32), (-457, 80), (-913, 160),
  (-57, 10), (-911, 160)]

private theorem q7F_zneg_025_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-231, 40) (-923, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-923, 160) (-461, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-461, 80) (-921, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-921, 160) (-23, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-23, 4) (-919, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-919, 160) (-459, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-459, 80) (-917, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-917, 160) (-229, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-229, 40) (-183, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-183, 32) (-457, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-457, 80) (-913, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-913, 160) (-57, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_025_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-57, 10) (-911, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_025 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_025_b = true := by
  simp only [q7F_zneg_025_b, cellsOK, q7F_zneg_025_cell0, q7F_zneg_025_cell1, q7F_zneg_025_cell2, q7F_zneg_025_cell3, q7F_zneg_025_cell4, q7F_zneg_025_cell5, q7F_zneg_025_cell6, q7F_zneg_025_cell7, q7F_zneg_025_cell8, q7F_zneg_025_cell9, q7F_zneg_025_cell10, q7F_zneg_025_cell11, q7F_zneg_025_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 338..350 of piece `zneg` (q = 7). -/
def q7F_zneg_026_b : List QF := [
  (-911, 160), (-91, 16), (-909, 160), (-227, 40),
  (-907, 160), (-453, 80), (-181, 32), (-113, 20),
  (-903, 160), (-451, 80), (-901, 160), (-45, 8),
  (-899, 160), (-449, 80)]

private theorem q7F_zneg_026_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-911, 160) (-91, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-91, 16) (-909, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-909, 160) (-227, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-227, 40) (-907, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-907, 160) (-453, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-453, 80) (-181, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-181, 32) (-113, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-113, 20) (-903, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-903, 160) (-451, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-451, 80) (-901, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-901, 160) (-45, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-45, 8) (-899, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_026_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-899, 160) (-449, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_026 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_026_b = true := by
  simp only [q7F_zneg_026_b, cellsOK, q7F_zneg_026_cell0, q7F_zneg_026_cell1, q7F_zneg_026_cell2, q7F_zneg_026_cell3, q7F_zneg_026_cell4, q7F_zneg_026_cell5, q7F_zneg_026_cell6, q7F_zneg_026_cell7, q7F_zneg_026_cell8, q7F_zneg_026_cell9, q7F_zneg_026_cell10, q7F_zneg_026_cell11, q7F_zneg_026_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 351..363 of piece `zneg` (q = 7). -/
def q7F_zneg_027_b : List QF := [
  (-449, 80), (-897, 160), (-28, 5), (-179, 32),
  (-447, 80), (-893, 160), (-223, 40), (-891, 160),
  (-89, 16), (-889, 160), (-111, 20), (-887, 160),
  (-443, 80), (-177, 32)]

private theorem q7F_zneg_027_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-449, 80) (-897, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-897, 160) (-28, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-28, 5) (-179, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-179, 32) (-447, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-447, 80) (-893, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-893, 160) (-223, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-223, 40) (-891, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-891, 160) (-89, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-89, 16) (-889, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-889, 160) (-111, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-111, 20) (-887, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-887, 160) (-443, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_027_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-443, 80) (-177, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_027 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_027_b = true := by
  simp only [q7F_zneg_027_b, cellsOK, q7F_zneg_027_cell0, q7F_zneg_027_cell1, q7F_zneg_027_cell2, q7F_zneg_027_cell3, q7F_zneg_027_cell4, q7F_zneg_027_cell5, q7F_zneg_027_cell6, q7F_zneg_027_cell7, q7F_zneg_027_cell8, q7F_zneg_027_cell9, q7F_zneg_027_cell10, q7F_zneg_027_cell11, q7F_zneg_027_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 364..376 of piece `zneg` (q = 7). -/
def q7F_zneg_028_b : List QF := [
  (-177, 32), (-221, 40), (-883, 160), (-441, 80),
  (-881, 160), (-11, 2), (-879, 160), (-439, 80),
  (-877, 160), (-219, 40), (-175, 32), (-437, 80),
  (-873, 160), (-109, 20)]

private theorem q7F_zneg_028_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-177, 32) (-221, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-221, 40) (-883, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-883, 160) (-441, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-441, 80) (-881, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-881, 160) (-11, 2)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-11, 2) (-879, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-879, 160) (-439, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-439, 80) (-877, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-877, 160) (-219, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-219, 40) (-175, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-175, 32) (-437, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-437, 80) (-873, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_028_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-873, 160) (-109, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_028 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_028_b = true := by
  simp only [q7F_zneg_028_b, cellsOK, q7F_zneg_028_cell0, q7F_zneg_028_cell1, q7F_zneg_028_cell2, q7F_zneg_028_cell3, q7F_zneg_028_cell4, q7F_zneg_028_cell5, q7F_zneg_028_cell6, q7F_zneg_028_cell7, q7F_zneg_028_cell8, q7F_zneg_028_cell9, q7F_zneg_028_cell10, q7F_zneg_028_cell11, q7F_zneg_028_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 377..389 of piece `zneg` (q = 7). -/
def q7F_zneg_029_b : List QF := [
  (-109, 20), (-871, 160), (-87, 16), (-869, 160),
  (-217, 40), (-867, 160), (-433, 80), (-173, 32),
  (-27, 5), (-863, 160), (-431, 80), (-861, 160),
  (-43, 8), (-859, 160)]

private theorem q7F_zneg_029_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-109, 20) (-871, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-871, 160) (-87, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-87, 16) (-869, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-869, 160) (-217, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-217, 40) (-867, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-867, 160) (-433, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-433, 80) (-173, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-173, 32) (-27, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 5) (-863, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-863, 160) (-431, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-431, 80) (-861, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-861, 160) (-43, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_029_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-43, 8) (-859, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_029 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_029_b = true := by
  simp only [q7F_zneg_029_b, cellsOK, q7F_zneg_029_cell0, q7F_zneg_029_cell1, q7F_zneg_029_cell2, q7F_zneg_029_cell3, q7F_zneg_029_cell4, q7F_zneg_029_cell5, q7F_zneg_029_cell6, q7F_zneg_029_cell7, q7F_zneg_029_cell8, q7F_zneg_029_cell9, q7F_zneg_029_cell10, q7F_zneg_029_cell11, q7F_zneg_029_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
