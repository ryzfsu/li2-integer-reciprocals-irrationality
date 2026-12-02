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

public import Li2Lean.V.EnergyCertI.Q2Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 168..173 of piece `arc2` (q = 2). -/
def q2F_arc2_028_b : List QF := [
  (21, 32), (169, 256), (85, 128), (171, 256),
  (43, 64), (173, 256), (87, 128)]

private theorem root088_m3_q2F_arc2_028_cell000 :
    qlt (21, 32) (169, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (21, 32) (169, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_028_cell001 :
    qlt (169, 256) (85, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (169, 256) (85, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_028_cell002 :
    qlt (85, 128) (171, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (85, 128) (171, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_028_cell003 :
    qlt (171, 256) (43, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (171, 256) (43, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_028_cell004 :
    qlt (43, 64) (173, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (43, 64) (173, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_028_cell005 :
    qlt (173, 256) (87, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (173, 256) (87, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_028 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_028_b = true := by
  simp only [q2F_arc2_028_b, cellsOK, root088_m3_q2F_arc2_028_cell000.1, root088_m3_q2F_arc2_028_cell000.2, root088_m3_q2F_arc2_028_cell001.1, root088_m3_q2F_arc2_028_cell001.2, root088_m3_q2F_arc2_028_cell002.1, root088_m3_q2F_arc2_028_cell002.2, root088_m3_q2F_arc2_028_cell003.1, root088_m3_q2F_arc2_028_cell003.2, root088_m3_q2F_arc2_028_cell004.1, root088_m3_q2F_arc2_028_cell004.2, root088_m3_q2F_arc2_028_cell005.1, root088_m3_q2F_arc2_028_cell005.2, Bool.true_and]

/-- Breakpoints of cells 174..179 of piece `arc2` (q = 2). -/
def q2F_arc2_029_b : List QF := [
  (87, 128), (175, 256), (11, 16), (177, 256),
  (89, 128), (179, 256), (45, 64)]

private theorem root088_m3_q2F_arc2_029_cell000 :
    qlt (87, 128) (175, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (87, 128) (175, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_029_cell001 :
    qlt (175, 256) (11, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (175, 256) (11, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_029_cell002 :
    qlt (11, 16) (177, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (11, 16) (177, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_029_cell003 :
    qlt (177, 256) (89, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (177, 256) (89, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_029_cell004 :
    qlt (89, 128) (179, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (89, 128) (179, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_029_cell005 :
    qlt (179, 256) (45, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (179, 256) (45, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_029 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_029_b = true := by
  simp only [q2F_arc2_029_b, cellsOK, root088_m3_q2F_arc2_029_cell000.1, root088_m3_q2F_arc2_029_cell000.2, root088_m3_q2F_arc2_029_cell001.1, root088_m3_q2F_arc2_029_cell001.2, root088_m3_q2F_arc2_029_cell002.1, root088_m3_q2F_arc2_029_cell002.2, root088_m3_q2F_arc2_029_cell003.1, root088_m3_q2F_arc2_029_cell003.2, root088_m3_q2F_arc2_029_cell004.1, root088_m3_q2F_arc2_029_cell004.2, root088_m3_q2F_arc2_029_cell005.1, root088_m3_q2F_arc2_029_cell005.2, Bool.true_and]

/-- Breakpoints of cells 180..185 of piece `arc2` (q = 2). -/
def q2F_arc2_030_b : List QF := [
  (45, 64), (181, 256), (91, 128), (183, 256),
  (23, 32), (185, 256), (93, 128)]

private theorem root088_m3_q2F_arc2_030_cell000 :
    qlt (45, 64) (181, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (45, 64) (181, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_030_cell001 :
    qlt (181, 256) (91, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (181, 256) (91, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_030_cell002 :
    qlt (91, 128) (183, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (91, 128) (183, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_030_cell003 :
    qlt (183, 256) (23, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (183, 256) (23, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_030_cell004 :
    qlt (23, 32) (185, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (23, 32) (185, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_030_cell005 :
    qlt (185, 256) (93, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (185, 256) (93, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_030 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_030_b = true := by
  simp only [q2F_arc2_030_b, cellsOK, root088_m3_q2F_arc2_030_cell000.1, root088_m3_q2F_arc2_030_cell000.2, root088_m3_q2F_arc2_030_cell001.1, root088_m3_q2F_arc2_030_cell001.2, root088_m3_q2F_arc2_030_cell002.1, root088_m3_q2F_arc2_030_cell002.2, root088_m3_q2F_arc2_030_cell003.1, root088_m3_q2F_arc2_030_cell003.2, root088_m3_q2F_arc2_030_cell004.1, root088_m3_q2F_arc2_030_cell004.2, root088_m3_q2F_arc2_030_cell005.1, root088_m3_q2F_arc2_030_cell005.2, Bool.true_and]

/-- Breakpoints of cells 186..191 of piece `arc2` (q = 2). -/
def q2F_arc2_031_b : List QF := [
  (93, 128), (187, 256), (47, 64), (189, 256),
  (95, 128), (191, 256), (3, 4)]

private theorem root088_m3_q2F_arc2_031_cell000 :
    qlt (93, 128) (187, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (93, 128) (187, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_031_cell001 :
    qlt (187, 256) (47, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (187, 256) (47, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_031_cell002 :
    qlt (47, 64) (189, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (47, 64) (189, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_031_cell003 :
    qlt (189, 256) (95, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (189, 256) (95, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_031_cell004 :
    qlt (95, 128) (191, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (95, 128) (191, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_031_cell005 :
    qlt (191, 256) (3, 4) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (191, 256) (3, 4)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_031 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_031_b = true := by
  simp only [q2F_arc2_031_b, cellsOK, root088_m3_q2F_arc2_031_cell000.1, root088_m3_q2F_arc2_031_cell000.2, root088_m3_q2F_arc2_031_cell001.1, root088_m3_q2F_arc2_031_cell001.2, root088_m3_q2F_arc2_031_cell002.1, root088_m3_q2F_arc2_031_cell002.2, root088_m3_q2F_arc2_031_cell003.1, root088_m3_q2F_arc2_031_cell003.2, root088_m3_q2F_arc2_031_cell004.1, root088_m3_q2F_arc2_031_cell004.2, root088_m3_q2F_arc2_031_cell005.1, root088_m3_q2F_arc2_031_cell005.2, Bool.true_and]

/-- Breakpoints of cells 192..197 of piece `arc2` (q = 2). -/
def q2F_arc2_032_b : List QF := [
  (3, 4), (193, 256), (97, 128), (195, 256),
  (49, 64), (197, 256), (99, 128)]

private theorem root088_m3_q2F_arc2_032_cell000 :
    qlt (3, 4) (193, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (3, 4) (193, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_032_cell001 :
    qlt (193, 256) (97, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (193, 256) (97, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_032_cell002 :
    qlt (97, 128) (195, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (97, 128) (195, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_032_cell003 :
    qlt (195, 256) (49, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (195, 256) (49, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_032_cell004 :
    qlt (49, 64) (197, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (49, 64) (197, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_032_cell005 :
    qlt (197, 256) (99, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (197, 256) (99, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_032 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_032_b = true := by
  simp only [q2F_arc2_032_b, cellsOK, root088_m3_q2F_arc2_032_cell000.1, root088_m3_q2F_arc2_032_cell000.2, root088_m3_q2F_arc2_032_cell001.1, root088_m3_q2F_arc2_032_cell001.2, root088_m3_q2F_arc2_032_cell002.1, root088_m3_q2F_arc2_032_cell002.2, root088_m3_q2F_arc2_032_cell003.1, root088_m3_q2F_arc2_032_cell003.2, root088_m3_q2F_arc2_032_cell004.1, root088_m3_q2F_arc2_032_cell004.2, root088_m3_q2F_arc2_032_cell005.1, root088_m3_q2F_arc2_032_cell005.2, Bool.true_and]

/-- Breakpoints of cells 198..203 of piece `arc2` (q = 2). -/
def q2F_arc2_033_b : List QF := [
  (99, 128), (199, 256), (25, 32), (201, 256),
  (101, 128), (203, 256), (51, 64)]

private theorem root088_m3_q2F_arc2_033_cell000 :
    qlt (99, 128) (199, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (99, 128) (199, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_033_cell001 :
    qlt (199, 256) (25, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (199, 256) (25, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_033_cell002 :
    qlt (25, 32) (201, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (25, 32) (201, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_033_cell003 :
    qlt (201, 256) (101, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (201, 256) (101, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_033_cell004 :
    qlt (101, 128) (203, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (101, 128) (203, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_033_cell005 :
    qlt (203, 256) (51, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (203, 256) (51, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_033 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_033_b = true := by
  simp only [q2F_arc2_033_b, cellsOK, root088_m3_q2F_arc2_033_cell000.1, root088_m3_q2F_arc2_033_cell000.2, root088_m3_q2F_arc2_033_cell001.1, root088_m3_q2F_arc2_033_cell001.2, root088_m3_q2F_arc2_033_cell002.1, root088_m3_q2F_arc2_033_cell002.2, root088_m3_q2F_arc2_033_cell003.1, root088_m3_q2F_arc2_033_cell003.2, root088_m3_q2F_arc2_033_cell004.1, root088_m3_q2F_arc2_033_cell004.2, root088_m3_q2F_arc2_033_cell005.1, root088_m3_q2F_arc2_033_cell005.2, Bool.true_and]

/-- Breakpoints of cells 204..209 of piece `arc2` (q = 2). -/
def q2F_arc2_034_b : List QF := [
  (51, 64), (205, 256), (103, 128), (207, 256),
  (13, 16), (209, 256), (105, 128)]

private theorem root088_m3_q2F_arc2_034_cell000 :
    qlt (51, 64) (205, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (51, 64) (205, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_034_cell001 :
    qlt (205, 256) (103, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (205, 256) (103, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_034_cell002 :
    qlt (103, 128) (207, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (103, 128) (207, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_034_cell003 :
    qlt (207, 256) (13, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (207, 256) (13, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_034_cell004 :
    qlt (13, 16) (209, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (13, 16) (209, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_034_cell005 :
    qlt (209, 256) (105, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (209, 256) (105, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_034 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_034_b = true := by
  simp only [q2F_arc2_034_b, cellsOK, root088_m3_q2F_arc2_034_cell000.1, root088_m3_q2F_arc2_034_cell000.2, root088_m3_q2F_arc2_034_cell001.1, root088_m3_q2F_arc2_034_cell001.2, root088_m3_q2F_arc2_034_cell002.1, root088_m3_q2F_arc2_034_cell002.2, root088_m3_q2F_arc2_034_cell003.1, root088_m3_q2F_arc2_034_cell003.2, root088_m3_q2F_arc2_034_cell004.1, root088_m3_q2F_arc2_034_cell004.2, root088_m3_q2F_arc2_034_cell005.1, root088_m3_q2F_arc2_034_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
