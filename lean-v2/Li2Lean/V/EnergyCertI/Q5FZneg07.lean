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

/-- Breakpoints of cells 546..558 of piece `zneg` (q = 5). -/
def q5F_zneg_042_b : List QF := [
  (-7883, 2560), (-123, 40), (-7861, 2560), (-785, 256),
  (-7839, 2560), (-1957, 640), (-7817, 2560), (-3903, 1280),
  (-1559, 512), (-973, 320), (-7773, 2560), (-3881, 1280),
  (-7751, 2560), (-387, 128)]

private theorem q5F_zneg_042_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7883, 2560) (-123, 40)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-123, 40) (-7861, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7861, 2560) (-785, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-785, 256) (-7839, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7839, 2560) (-1957, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1957, 640) (-7817, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7817, 2560) (-3903, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3903, 1280) (-1559, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1559, 512) (-973, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-973, 320) (-7773, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7773, 2560) (-3881, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3881, 1280) (-7751, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_042_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7751, 2560) (-387, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_042 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_042_b = true := by
  simp only [q5F_zneg_042_b, cellsOK, q5F_zneg_042_cell0, q5F_zneg_042_cell1, q5F_zneg_042_cell2, q5F_zneg_042_cell3, q5F_zneg_042_cell4, q5F_zneg_042_cell5, q5F_zneg_042_cell6, q5F_zneg_042_cell7, q5F_zneg_042_cell8, q5F_zneg_042_cell9, q5F_zneg_042_cell10, q5F_zneg_042_cell11, q5F_zneg_042_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 559..571 of piece `zneg` (q = 5). -/
def q5F_zneg_043_b : List QF := [
  (-387, 128), (-7729, 2560), (-3859, 1280), (-7707, 2560),
  (-481, 160), (-1537, 512), (-3837, 1280), (-7663, 2560),
  (-1913, 640), (-7641, 2560), (-763, 256), (-7619, 2560),
  (-951, 320), (-7597, 2560)]

private theorem q5F_zneg_043_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-387, 128) (-7729, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7729, 2560) (-3859, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3859, 1280) (-7707, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7707, 2560) (-481, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-481, 160) (-1537, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1537, 512) (-3837, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3837, 1280) (-7663, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7663, 2560) (-1913, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1913, 640) (-7641, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7641, 2560) (-763, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-763, 256) (-7619, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7619, 2560) (-951, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_043_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-951, 320) (-7597, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_043 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_043_b = true := by
  simp only [q5F_zneg_043_b, cellsOK, q5F_zneg_043_cell0, q5F_zneg_043_cell1, q5F_zneg_043_cell2, q5F_zneg_043_cell3, q5F_zneg_043_cell4, q5F_zneg_043_cell5, q5F_zneg_043_cell6, q5F_zneg_043_cell7, q5F_zneg_043_cell8, q5F_zneg_043_cell9, q5F_zneg_043_cell10, q5F_zneg_043_cell11, q5F_zneg_043_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 572..584 of piece `zneg` (q = 5). -/
def q5F_zneg_044_b : List QF := [
  (-7597, 2560), (-3793, 1280), (-1515, 512), (-1891, 640),
  (-7553, 2560), (-3771, 1280), (-7531, 2560), (-47, 16),
  (-7509, 2560), (-3749, 1280), (-7487, 2560), (-1869, 640),
  (-1493, 512), (-3727, 1280)]

private theorem q5F_zneg_044_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7597, 2560) (-3793, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3793, 1280) (-1515, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1515, 512) (-1891, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1891, 640) (-7553, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7553, 2560) (-3771, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3771, 1280) (-7531, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7531, 2560) (-47, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-47, 16) (-7509, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7509, 2560) (-3749, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3749, 1280) (-7487, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7487, 2560) (-1869, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1869, 640) (-1493, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_044_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1493, 512) (-3727, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_044 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_044_b = true := by
  simp only [q5F_zneg_044_b, cellsOK, q5F_zneg_044_cell0, q5F_zneg_044_cell1, q5F_zneg_044_cell2, q5F_zneg_044_cell3, q5F_zneg_044_cell4, q5F_zneg_044_cell5, q5F_zneg_044_cell6, q5F_zneg_044_cell7, q5F_zneg_044_cell8, q5F_zneg_044_cell9, q5F_zneg_044_cell10, q5F_zneg_044_cell11, q5F_zneg_044_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 585..597 of piece `zneg` (q = 5). -/
def q5F_zneg_045_b : List QF := [
  (-3727, 1280), (-7443, 2560), (-929, 320), (-7421, 2560),
  (-741, 256), (-7399, 2560), (-1847, 640), (-7377, 2560),
  (-3683, 1280), (-1471, 512), (-459, 160), (-7333, 2560),
  (-3661, 1280), (-7311, 2560)]

private theorem q5F_zneg_045_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3727, 1280) (-7443, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7443, 2560) (-929, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-929, 320) (-7421, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7421, 2560) (-741, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-741, 256) (-7399, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7399, 2560) (-1847, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1847, 640) (-7377, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7377, 2560) (-3683, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3683, 1280) (-1471, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1471, 512) (-459, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-459, 160) (-7333, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7333, 2560) (-3661, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_045_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3661, 1280) (-7311, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_045 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_045_b = true := by
  simp only [q5F_zneg_045_b, cellsOK, q5F_zneg_045_cell0, q5F_zneg_045_cell1, q5F_zneg_045_cell2, q5F_zneg_045_cell3, q5F_zneg_045_cell4, q5F_zneg_045_cell5, q5F_zneg_045_cell6, q5F_zneg_045_cell7, q5F_zneg_045_cell8, q5F_zneg_045_cell9, q5F_zneg_045_cell10, q5F_zneg_045_cell11, q5F_zneg_045_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 598..610 of piece `zneg` (q = 5). -/
def q5F_zneg_046_b : List QF := [
  (-7311, 2560), (-365, 128), (-7289, 2560), (-3639, 1280),
  (-7267, 2560), (-907, 320), (-1449, 512), (-3617, 1280),
  (-7223, 2560), (-1803, 640), (-7201, 2560), (-719, 256),
  (-7179, 2560), (-14, 5)]

private theorem q5F_zneg_046_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7311, 2560) (-365, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-365, 128) (-7289, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7289, 2560) (-3639, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3639, 1280) (-7267, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7267, 2560) (-907, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-907, 320) (-1449, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1449, 512) (-3617, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3617, 1280) (-7223, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7223, 2560) (-1803, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1803, 640) (-7201, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7201, 2560) (-719, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-719, 256) (-7179, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_046_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7179, 2560) (-14, 5)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_046 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_046_b = true := by
  simp only [q5F_zneg_046_b, cellsOK, q5F_zneg_046_cell0, q5F_zneg_046_cell1, q5F_zneg_046_cell2, q5F_zneg_046_cell3, q5F_zneg_046_cell4, q5F_zneg_046_cell5, q5F_zneg_046_cell6, q5F_zneg_046_cell7, q5F_zneg_046_cell8, q5F_zneg_046_cell9, q5F_zneg_046_cell10, q5F_zneg_046_cell11, q5F_zneg_046_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 611..623 of piece `zneg` (q = 5). -/
def q5F_zneg_047_b : List QF := [
  (-14, 5), (-7157, 2560), (-3573, 1280), (-1427, 512),
  (-1781, 640), (-7113, 2560), (-3551, 1280), (-7091, 2560),
  (-177, 64), (-7069, 2560), (-3529, 1280), (-7047, 2560),
  (-1759, 640), (-1405, 512)]

private theorem q5F_zneg_047_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-14, 5) (-7157, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7157, 2560) (-3573, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3573, 1280) (-1427, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1427, 512) (-1781, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1781, 640) (-7113, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7113, 2560) (-3551, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3551, 1280) (-7091, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7091, 2560) (-177, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-177, 64) (-7069, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7069, 2560) (-3529, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3529, 1280) (-7047, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7047, 2560) (-1759, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_047_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1759, 640) (-1405, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_047 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_047_b = true := by
  simp only [q5F_zneg_047_b, cellsOK, q5F_zneg_047_cell0, q5F_zneg_047_cell1, q5F_zneg_047_cell2, q5F_zneg_047_cell3, q5F_zneg_047_cell4, q5F_zneg_047_cell5, q5F_zneg_047_cell6, q5F_zneg_047_cell7, q5F_zneg_047_cell8, q5F_zneg_047_cell9, q5F_zneg_047_cell10, q5F_zneg_047_cell11, q5F_zneg_047_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
