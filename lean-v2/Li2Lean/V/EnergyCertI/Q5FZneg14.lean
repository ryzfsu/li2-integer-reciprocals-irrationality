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

/-- Breakpoints of cells 1092..1104 of piece `zneg` (q = 5). -/
def q5F_zneg_084_b : List QF := [
  (-1877, 2560), (-933, 1280), (-371, 512), (-461, 640),
  (-1833, 2560), (-911, 1280), (-1811, 2560), (-45, 64),
  (-1789, 2560), (-889, 1280), (-1767, 2560), (-439, 640),
  (-349, 512), (-867, 1280)]

private theorem q5F_zneg_084_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1877, 2560) (-933, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-933, 1280) (-371, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-371, 512) (-461, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-461, 640) (-1833, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1833, 2560) (-911, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-911, 1280) (-1811, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1811, 2560) (-45, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-45, 64) (-1789, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1789, 2560) (-889, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-889, 1280) (-1767, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1767, 2560) (-439, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-439, 640) (-349, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_084_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-349, 512) (-867, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_084 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_084_b = true := by
  simp only [q5F_zneg_084_b, cellsOK, q5F_zneg_084_cell0, q5F_zneg_084_cell1, q5F_zneg_084_cell2, q5F_zneg_084_cell3, q5F_zneg_084_cell4, q5F_zneg_084_cell5, q5F_zneg_084_cell6, q5F_zneg_084_cell7, q5F_zneg_084_cell8, q5F_zneg_084_cell9, q5F_zneg_084_cell10, q5F_zneg_084_cell11, q5F_zneg_084_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1105..1117 of piece `zneg` (q = 5). -/
def q5F_zneg_085_b : List QF := [
  (-867, 1280), (-1723, 2560), (-107, 160), (-1701, 2560),
  (-169, 256), (-1679, 2560), (-417, 640), (-1657, 2560),
  (-823, 1280), (-327, 512), (-203, 320), (-1613, 2560),
  (-801, 1280), (-1591, 2560)]

private theorem q5F_zneg_085_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-867, 1280) (-1723, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1723, 2560) (-107, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-107, 160) (-1701, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1701, 2560) (-169, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-169, 256) (-1679, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1679, 2560) (-417, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-417, 640) (-1657, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1657, 2560) (-823, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-823, 1280) (-327, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-327, 512) (-203, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-203, 320) (-1613, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1613, 2560) (-801, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_085_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-801, 1280) (-1591, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_085 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_085_b = true := by
  simp only [q5F_zneg_085_b, cellsOK, q5F_zneg_085_cell0, q5F_zneg_085_cell1, q5F_zneg_085_cell2, q5F_zneg_085_cell3, q5F_zneg_085_cell4, q5F_zneg_085_cell5, q5F_zneg_085_cell6, q5F_zneg_085_cell7, q5F_zneg_085_cell8, q5F_zneg_085_cell9, q5F_zneg_085_cell10, q5F_zneg_085_cell11, q5F_zneg_085_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1118..1122 of piece `zneg` (q = 5). -/
def q5F_zneg_086_b : List QF := [
  (-1591, 2560), (-79, 128), (-1569, 2560), (-779, 1280),
  (-1547, 2560), (-3, 5)]

private theorem q5F_zneg_086_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1591, 2560) (-79, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_086_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-79, 128) (-1569, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_086_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1569, 2560) (-779, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_086_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-779, 1280) (-1547, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_086_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1547, 2560) (-3, 5)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 5 cells, about 920 transcendental evaluations (field mode). -/
theorem q5F_zneg_086 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_086_b = true := by
  simp only [q5F_zneg_086_b, cellsOK, q5F_zneg_086_cell0, q5F_zneg_086_cell1, q5F_zneg_086_cell2, q5F_zneg_086_cell3, q5F_zneg_086_cell4]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
