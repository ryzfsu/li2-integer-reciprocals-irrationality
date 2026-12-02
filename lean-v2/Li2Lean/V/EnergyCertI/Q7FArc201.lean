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

/-- Breakpoints of cells 42..47 of piece `arc2` (q = 7). -/
def q7F_arc2_007_b : List QF := [
  (21, 128), (43, 256), (11, 64), (45, 256),
  (23, 128), (47, 256), (3, 16)]

private theorem q7F_arc2_007_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (21, 128) (43, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_007_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (43, 256) (11, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_007_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (11, 64) (45, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_007_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (45, 256) (23, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_007_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (23, 128) (47, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_007_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (47, 256) (3, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_007 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_007_b = true := by
  simp only [q7F_arc2_007_b, cellsOK, q7F_arc2_007_cell0, q7F_arc2_007_cell1, q7F_arc2_007_cell2, q7F_arc2_007_cell3, q7F_arc2_007_cell4, q7F_arc2_007_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 48..53 of piece `arc2` (q = 7). -/
def q7F_arc2_008_b : List QF := [
  (3, 16), (49, 256), (25, 128), (51, 256),
  (13, 64), (53, 256), (27, 128)]

private theorem q7F_arc2_008_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (3, 16) (49, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_008_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (49, 256) (25, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_008_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (25, 128) (51, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_008_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (51, 256) (13, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_008_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (13, 64) (53, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_008_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (53, 256) (27, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_008 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_008_b = true := by
  simp only [q7F_arc2_008_b, cellsOK, q7F_arc2_008_cell0, q7F_arc2_008_cell1, q7F_arc2_008_cell2, q7F_arc2_008_cell3, q7F_arc2_008_cell4, q7F_arc2_008_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 54..59 of piece `arc2` (q = 7). -/
def q7F_arc2_009_b : List QF := [
  (27, 128), (55, 256), (7, 32), (57, 256),
  (29, 128), (59, 256), (15, 64)]

private theorem q7F_arc2_009_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (27, 128) (55, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_009_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (55, 256) (7, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_009_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (7, 32) (57, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_009_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (57, 256) (29, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_009_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (29, 128) (59, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_009_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (59, 256) (15, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_009 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_009_b = true := by
  simp only [q7F_arc2_009_b, cellsOK, q7F_arc2_009_cell0, q7F_arc2_009_cell1, q7F_arc2_009_cell2, q7F_arc2_009_cell3, q7F_arc2_009_cell4, q7F_arc2_009_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 60..65 of piece `arc2` (q = 7). -/
def q7F_arc2_010_b : List QF := [
  (15, 64), (61, 256), (31, 128), (63, 256),
  (1, 4), (65, 256), (33, 128)]

private theorem q7F_arc2_010_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (15, 64) (61, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_010_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (61, 256) (31, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_010_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (31, 128) (63, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_010_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (63, 256) (1, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_010_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (1, 4) (65, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_010_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (65, 256) (33, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_010 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_010_b = true := by
  simp only [q7F_arc2_010_b, cellsOK, q7F_arc2_010_cell0, q7F_arc2_010_cell1, q7F_arc2_010_cell2, q7F_arc2_010_cell3, q7F_arc2_010_cell4, q7F_arc2_010_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 66..71 of piece `arc2` (q = 7). -/
def q7F_arc2_011_b : List QF := [
  (33, 128), (67, 256), (17, 64), (69, 256),
  (35, 128), (71, 256), (9, 32)]

private theorem q7F_arc2_011_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (33, 128) (67, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_011_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (67, 256) (17, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_011_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (17, 64) (69, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_011_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (69, 256) (35, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_011_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (35, 128) (71, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_011_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (71, 256) (9, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_011 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_011_b = true := by
  simp only [q7F_arc2_011_b, cellsOK, q7F_arc2_011_cell0, q7F_arc2_011_cell1, q7F_arc2_011_cell2, q7F_arc2_011_cell3, q7F_arc2_011_cell4, q7F_arc2_011_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 72..77 of piece `arc2` (q = 7). -/
def q7F_arc2_012_b : List QF := [
  (9, 32), (73, 256), (37, 128), (75, 256),
  (19, 64), (77, 256), (39, 128)]

private theorem q7F_arc2_012_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (9, 32) (73, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_012_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (73, 256) (37, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_012_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (37, 128) (75, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_012_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (75, 256) (19, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_012_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (19, 64) (77, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_012_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (77, 256) (39, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_012 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_012_b = true := by
  simp only [q7F_arc2_012_b, cellsOK, q7F_arc2_012_cell0, q7F_arc2_012_cell1, q7F_arc2_012_cell2, q7F_arc2_012_cell3, q7F_arc2_012_cell4, q7F_arc2_012_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 78..83 of piece `arc2` (q = 7). -/
def q7F_arc2_013_b : List QF := [
  (39, 128), (79, 256), (5, 16), (81, 256),
  (41, 128), (83, 256), (21, 64)]

private theorem q7F_arc2_013_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (39, 128) (79, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_013_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (79, 256) (5, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_013_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (5, 16) (81, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_013_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (81, 256) (41, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_013_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (41, 128) (83, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc2_013_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc2 (83, 256) (21, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc2_013 :
    cellsOK (fieldUB q7D 7 vLogRF .arc2) (kzQ 7) q7F_arc2_013_b = true := by
  simp only [q7F_arc2_013_b, cellsOK, q7F_arc2_013_cell0, q7F_arc2_013_cell1, q7F_arc2_013_cell2, q7F_arc2_013_cell3, q7F_arc2_013_cell4, q7F_arc2_013_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
