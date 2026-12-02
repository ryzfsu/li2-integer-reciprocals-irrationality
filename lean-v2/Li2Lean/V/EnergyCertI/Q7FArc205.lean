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

/-- Breakpoints of cells 210..215 of piece `arc2` (q = 7). -/
def q7F_arc2_035_b : List QF := [
  (107, 128), (215, 256), (27, 32), (109, 128),
  (55, 64), (111, 128), (7, 8)]

private theorem q7F_arc2_035_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (107, 128) (215, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_035_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (215, 256) (27, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_035_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (27, 32) (109, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_035_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (109, 128) (55, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_035_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (55, 64) (111, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_035_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (111, 128) (7, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_035 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_035_b = true := by
  simp only [q7F_arc2_035_b, cellsOK, q7F_arc2_035_cell0, q7F_arc2_035_cell1, q7F_arc2_035_cell2, q7F_arc2_035_cell3, q7F_arc2_035_cell4, q7F_arc2_035_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 216..221 of piece `arc2` (q = 7). -/
def q7F_arc2_036_b : List QF := [
  (7, 8), (113, 128), (57, 64), (115, 128),
  (29, 32), (117, 128), (59, 64)]

private theorem q7F_arc2_036_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (7, 8) (113, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_036_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (113, 128) (57, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_036_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (57, 64) (115, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_036_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (115, 128) (29, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_036_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (29, 32) (117, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_036_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (117, 128) (59, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_036 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_036_b = true := by
  simp only [q7F_arc2_036_b, cellsOK, q7F_arc2_036_cell0, q7F_arc2_036_cell1, q7F_arc2_036_cell2, q7F_arc2_036_cell3, q7F_arc2_036_cell4, q7F_arc2_036_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 222..227 of piece `arc2` (q = 7). -/
def q7F_arc2_037_b : List QF := [
  (59, 64), (119, 128), (15, 16), (121, 128),
  (61, 64), (123, 128), (31, 32)]

private theorem q7F_arc2_037_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (59, 64) (119, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_037_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (119, 128) (15, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_037_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (15, 16) (121, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_037_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (121, 128) (61, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_037_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (61, 64) (123, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_037_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (123, 128) (31, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_037 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_037_b = true := by
  simp only [q7F_arc2_037_b, cellsOK, q7F_arc2_037_cell0, q7F_arc2_037_cell1, q7F_arc2_037_cell2, q7F_arc2_037_cell3, q7F_arc2_037_cell4, q7F_arc2_037_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 228..231 of piece `arc2` (q = 7). -/
def q7F_arc2_038_b : List QF := [
  (31, 32), (125, 128), (63, 64), (127, 128),
  (1, 1)]

private theorem q7F_arc2_038_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (31, 32) (125, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_038_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (125, 128) (63, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_038_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (63, 64) (127, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_038_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (127, 128) (1, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 4 cells, about 1412 transcendental evaluations (field mode). -/
theorem q7F_arc2_038 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_038_b = true := by
  simp only [q7F_arc2_038_b, cellsOK, q7F_arc2_038_cell0, q7F_arc2_038_cell1, q7F_arc2_038_cell2, q7F_arc2_038_cell3]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
