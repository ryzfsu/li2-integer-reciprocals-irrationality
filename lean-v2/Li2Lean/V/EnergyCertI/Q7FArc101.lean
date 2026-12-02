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

/-- Breakpoints of cells 42..47 of piece `arc1` (q = 7). -/
def q7F_arc1_007_b : List QF := [
  (161, 256), (81, 128), (163, 256), (41, 64),
  (165, 256), (83, 128), (167, 256)]

private theorem q7F_arc1_007_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (161, 256) (81, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_007_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (81, 128) (163, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_007_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (163, 256) (41, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_007_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (41, 64) (165, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_007_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (165, 256) (83, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_007_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (83, 128) (167, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_007 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_007_b = true := by
  simp only [q7F_arc1_007_b, cellsOK, q7F_arc1_007_cell0, q7F_arc1_007_cell1, q7F_arc1_007_cell2, q7F_arc1_007_cell3, q7F_arc1_007_cell4, q7F_arc1_007_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 48..53 of piece `arc1` (q = 7). -/
def q7F_arc1_008_b : List QF := [
  (167, 256), (21, 32), (169, 256), (85, 128),
  (171, 256), (43, 64), (173, 256)]

private theorem q7F_arc1_008_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (167, 256) (21, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_008_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (21, 32) (169, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_008_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (169, 256) (85, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_008_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (85, 128) (171, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_008_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (171, 256) (43, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_008_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (43, 64) (173, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_008 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_008_b = true := by
  simp only [q7F_arc1_008_b, cellsOK, q7F_arc1_008_cell0, q7F_arc1_008_cell1, q7F_arc1_008_cell2, q7F_arc1_008_cell3, q7F_arc1_008_cell4, q7F_arc1_008_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 54..59 of piece `arc1` (q = 7). -/
def q7F_arc1_009_b : List QF := [
  (173, 256), (87, 128), (175, 256), (11, 16),
  (177, 256), (89, 128), (179, 256)]

private theorem q7F_arc1_009_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (173, 256) (87, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_009_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (87, 128) (175, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_009_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (175, 256) (11, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_009_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (11, 16) (177, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_009_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (177, 256) (89, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_009_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (89, 128) (179, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_009 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_009_b = true := by
  simp only [q7F_arc1_009_b, cellsOK, q7F_arc1_009_cell0, q7F_arc1_009_cell1, q7F_arc1_009_cell2, q7F_arc1_009_cell3, q7F_arc1_009_cell4, q7F_arc1_009_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 60..65 of piece `arc1` (q = 7). -/
def q7F_arc1_010_b : List QF := [
  (179, 256), (45, 64), (181, 256), (91, 128),
  (183, 256), (23, 32), (185, 256)]

private theorem q7F_arc1_010_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (179, 256) (45, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_010_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (45, 64) (181, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_010_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (181, 256) (91, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_010_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (91, 128) (183, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_010_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (183, 256) (23, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_010_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (23, 32) (185, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_010 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_010_b = true := by
  simp only [q7F_arc1_010_b, cellsOK, q7F_arc1_010_cell0, q7F_arc1_010_cell1, q7F_arc1_010_cell2, q7F_arc1_010_cell3, q7F_arc1_010_cell4, q7F_arc1_010_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 66..71 of piece `arc1` (q = 7). -/
def q7F_arc1_011_b : List QF := [
  (185, 256), (93, 128), (187, 256), (47, 64),
  (189, 256), (95, 128), (191, 256)]

private theorem q7F_arc1_011_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (185, 256) (93, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_011_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (93, 128) (187, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_011_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (187, 256) (47, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_011_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (47, 64) (189, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_011_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (189, 256) (95, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_011_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (95, 128) (191, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_011 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_011_b = true := by
  simp only [q7F_arc1_011_b, cellsOK, q7F_arc1_011_cell0, q7F_arc1_011_cell1, q7F_arc1_011_cell2, q7F_arc1_011_cell3, q7F_arc1_011_cell4, q7F_arc1_011_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 72..77 of piece `arc1` (q = 7). -/
def q7F_arc1_012_b : List QF := [
  (191, 256), (3, 4), (193, 256), (97, 128),
  (195, 256), (49, 64), (197, 256)]

private theorem q7F_arc1_012_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (191, 256) (3, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_012_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (3, 4) (193, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_012_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (193, 256) (97, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_012_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (97, 128) (195, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_012_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (195, 256) (49, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_012_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (49, 64) (197, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_012 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_012_b = true := by
  simp only [q7F_arc1_012_b, cellsOK, q7F_arc1_012_cell0, q7F_arc1_012_cell1, q7F_arc1_012_cell2, q7F_arc1_012_cell3, q7F_arc1_012_cell4, q7F_arc1_012_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 78..83 of piece `arc1` (q = 7). -/
def q7F_arc1_013_b : List QF := [
  (197, 256), (99, 128), (199, 256), (25, 32),
  (201, 256), (101, 128), (51, 64)]

private theorem q7F_arc1_013_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (197, 256) (99, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_013_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (99, 128) (199, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_013_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (199, 256) (25, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_013_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (25, 32) (201, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_013_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (201, 256) (101, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_013_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (101, 128) (51, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_013 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_013_b = true := by
  simp only [q7F_arc1_013_b, cellsOK, q7F_arc1_013_cell0, q7F_arc1_013_cell1, q7F_arc1_013_cell2, q7F_arc1_013_cell3, q7F_arc1_013_cell4, q7F_arc1_013_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
