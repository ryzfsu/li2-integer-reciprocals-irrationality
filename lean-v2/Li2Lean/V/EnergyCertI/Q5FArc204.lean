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

/-- Breakpoints of cells 168..173 of piece `arc2` (q = 5). -/
def q5F_arc2_028_b : List QF := [
  (21, 32), (169, 256), (85, 128), (171, 256),
  (43, 64), (173, 256), (87, 128)]

private theorem q5F_arc2_028_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (21, 32) (169, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_028_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (169, 256) (85, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_028_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (85, 128) (171, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_028_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (171, 256) (43, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_028_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (43, 64) (173, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_028_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (173, 256) (87, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_028 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_028_b = true := by
  simp only [q5F_arc2_028_b, cellsOK, q5F_arc2_028_cell0, q5F_arc2_028_cell1, q5F_arc2_028_cell2, q5F_arc2_028_cell3, q5F_arc2_028_cell4, q5F_arc2_028_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 174..179 of piece `arc2` (q = 5). -/
def q5F_arc2_029_b : List QF := [
  (87, 128), (175, 256), (11, 16), (177, 256),
  (89, 128), (179, 256), (45, 64)]

private theorem q5F_arc2_029_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (87, 128) (175, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_029_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (175, 256) (11, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_029_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (11, 16) (177, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_029_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (177, 256) (89, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_029_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (89, 128) (179, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_029_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (179, 256) (45, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_029 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_029_b = true := by
  simp only [q5F_arc2_029_b, cellsOK, q5F_arc2_029_cell0, q5F_arc2_029_cell1, q5F_arc2_029_cell2, q5F_arc2_029_cell3, q5F_arc2_029_cell4, q5F_arc2_029_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 180..185 of piece `arc2` (q = 5). -/
def q5F_arc2_030_b : List QF := [
  (45, 64), (181, 256), (91, 128), (183, 256),
  (23, 32), (185, 256), (93, 128)]

private theorem q5F_arc2_030_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (45, 64) (181, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_030_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (181, 256) (91, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_030_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (91, 128) (183, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_030_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (183, 256) (23, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_030_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (23, 32) (185, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_030_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (185, 256) (93, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_030 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_030_b = true := by
  simp only [q5F_arc2_030_b, cellsOK, q5F_arc2_030_cell0, q5F_arc2_030_cell1, q5F_arc2_030_cell2, q5F_arc2_030_cell3, q5F_arc2_030_cell4, q5F_arc2_030_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 186..191 of piece `arc2` (q = 5). -/
def q5F_arc2_031_b : List QF := [
  (93, 128), (187, 256), (47, 64), (189, 256),
  (95, 128), (191, 256), (3, 4)]

private theorem q5F_arc2_031_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (93, 128) (187, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_031_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (187, 256) (47, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_031_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (47, 64) (189, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_031_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (189, 256) (95, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_031_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (95, 128) (191, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_031_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (191, 256) (3, 4)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_031 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_031_b = true := by
  simp only [q5F_arc2_031_b, cellsOK, q5F_arc2_031_cell0, q5F_arc2_031_cell1, q5F_arc2_031_cell2, q5F_arc2_031_cell3, q5F_arc2_031_cell4, q5F_arc2_031_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 192..197 of piece `arc2` (q = 5). -/
def q5F_arc2_032_b : List QF := [
  (3, 4), (193, 256), (97, 128), (195, 256),
  (49, 64), (197, 256), (99, 128)]

private theorem q5F_arc2_032_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (3, 4) (193, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_032_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (193, 256) (97, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_032_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (97, 128) (195, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_032_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (195, 256) (49, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_032_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (49, 64) (197, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_032_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (197, 256) (99, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_032 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_032_b = true := by
  simp only [q5F_arc2_032_b, cellsOK, q5F_arc2_032_cell0, q5F_arc2_032_cell1, q5F_arc2_032_cell2, q5F_arc2_032_cell3, q5F_arc2_032_cell4, q5F_arc2_032_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 198..203 of piece `arc2` (q = 5). -/
def q5F_arc2_033_b : List QF := [
  (99, 128), (199, 256), (25, 32), (201, 256),
  (101, 128), (51, 64), (205, 256)]

private theorem q5F_arc2_033_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (99, 128) (199, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_033_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (199, 256) (25, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_033_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (25, 32) (201, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_033_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (201, 256) (101, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_033_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (101, 128) (51, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_033_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (51, 64) (205, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_033 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_033_b = true := by
  simp only [q5F_arc2_033_b, cellsOK, q5F_arc2_033_cell0, q5F_arc2_033_cell1, q5F_arc2_033_cell2, q5F_arc2_033_cell3, q5F_arc2_033_cell4, q5F_arc2_033_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 204..209 of piece `arc2` (q = 5). -/
def q5F_arc2_034_b : List QF := [
  (205, 256), (103, 128), (207, 256), (13, 16),
  (209, 256), (105, 128), (211, 256)]

private theorem q5F_arc2_034_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (205, 256) (103, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_034_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (103, 128) (207, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_034_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (207, 256) (13, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_034_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (13, 16) (209, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_034_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (209, 256) (105, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_034_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (105, 128) (211, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_034 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_034_b = true := by
  simp only [q5F_arc2_034_b, cellsOK, q5F_arc2_034_cell0, q5F_arc2_034_cell1, q5F_arc2_034_cell2, q5F_arc2_034_cell3, q5F_arc2_034_cell4, q5F_arc2_034_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
