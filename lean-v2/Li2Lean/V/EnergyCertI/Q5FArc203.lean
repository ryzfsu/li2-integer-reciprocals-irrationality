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

/-- Breakpoints of cells 126..131 of piece `arc2` (q = 5). -/
def q5F_arc2_021_b : List QF := [
  (63, 128), (127, 256), (1, 2), (129, 256),
  (65, 128), (131, 256), (33, 64)]

private theorem q5F_arc2_021_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (63, 128) (127, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_021_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (127, 256) (1, 2)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_021_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 2) (129, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_021_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (129, 256) (65, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_021_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (65, 128) (131, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_021_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (131, 256) (33, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_021 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_021_b = true := by
  simp only [q5F_arc2_021_b, cellsOK, q5F_arc2_021_cell0, q5F_arc2_021_cell1, q5F_arc2_021_cell2, q5F_arc2_021_cell3, q5F_arc2_021_cell4, q5F_arc2_021_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 132..137 of piece `arc2` (q = 5). -/
def q5F_arc2_022_b : List QF := [
  (33, 64), (133, 256), (67, 128), (135, 256),
  (17, 32), (137, 256), (69, 128)]

private theorem q5F_arc2_022_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (33, 64) (133, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_022_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (133, 256) (67, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_022_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (67, 128) (135, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_022_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (135, 256) (17, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_022_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (17, 32) (137, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_022_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (137, 256) (69, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_022 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_022_b = true := by
  simp only [q5F_arc2_022_b, cellsOK, q5F_arc2_022_cell0, q5F_arc2_022_cell1, q5F_arc2_022_cell2, q5F_arc2_022_cell3, q5F_arc2_022_cell4, q5F_arc2_022_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 138..143 of piece `arc2` (q = 5). -/
def q5F_arc2_023_b : List QF := [
  (69, 128), (139, 256), (35, 64), (141, 256),
  (71, 128), (143, 256), (9, 16)]

private theorem q5F_arc2_023_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (69, 128) (139, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_023_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (139, 256) (35, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_023_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (35, 64) (141, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_023_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (141, 256) (71, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_023_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (71, 128) (143, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_023_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (143, 256) (9, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_023 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_023_b = true := by
  simp only [q5F_arc2_023_b, cellsOK, q5F_arc2_023_cell0, q5F_arc2_023_cell1, q5F_arc2_023_cell2, q5F_arc2_023_cell3, q5F_arc2_023_cell4, q5F_arc2_023_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 144..149 of piece `arc2` (q = 5). -/
def q5F_arc2_024_b : List QF := [
  (9, 16), (145, 256), (73, 128), (147, 256),
  (37, 64), (149, 256), (75, 128)]

private theorem q5F_arc2_024_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (9, 16) (145, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_024_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (145, 256) (73, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_024_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (73, 128) (147, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_024_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (147, 256) (37, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_024_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (37, 64) (149, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_024_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (149, 256) (75, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_024 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_024_b = true := by
  simp only [q5F_arc2_024_b, cellsOK, q5F_arc2_024_cell0, q5F_arc2_024_cell1, q5F_arc2_024_cell2, q5F_arc2_024_cell3, q5F_arc2_024_cell4, q5F_arc2_024_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 150..155 of piece `arc2` (q = 5). -/
def q5F_arc2_025_b : List QF := [
  (75, 128), (151, 256), (19, 32), (153, 256),
  (77, 128), (155, 256), (39, 64)]

private theorem q5F_arc2_025_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (75, 128) (151, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_025_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (151, 256) (19, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_025_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (19, 32) (153, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_025_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (153, 256) (77, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_025_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (77, 128) (155, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_025_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (155, 256) (39, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_025 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_025_b = true := by
  simp only [q5F_arc2_025_b, cellsOK, q5F_arc2_025_cell0, q5F_arc2_025_cell1, q5F_arc2_025_cell2, q5F_arc2_025_cell3, q5F_arc2_025_cell4, q5F_arc2_025_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 156..161 of piece `arc2` (q = 5). -/
def q5F_arc2_026_b : List QF := [
  (39, 64), (157, 256), (79, 128), (159, 256),
  (5, 8), (161, 256), (81, 128)]

private theorem q5F_arc2_026_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (39, 64) (157, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_026_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (157, 256) (79, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_026_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (79, 128) (159, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_026_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (159, 256) (5, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_026_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (5, 8) (161, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_026_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (161, 256) (81, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_026 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_026_b = true := by
  simp only [q5F_arc2_026_b, cellsOK, q5F_arc2_026_cell0, q5F_arc2_026_cell1, q5F_arc2_026_cell2, q5F_arc2_026_cell3, q5F_arc2_026_cell4, q5F_arc2_026_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 162..167 of piece `arc2` (q = 5). -/
def q5F_arc2_027_b : List QF := [
  (81, 128), (163, 256), (41, 64), (165, 256),
  (83, 128), (167, 256), (21, 32)]

private theorem q5F_arc2_027_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (81, 128) (163, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_027_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (163, 256) (41, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_027_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (41, 64) (165, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_027_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (165, 256) (83, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_027_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (83, 128) (167, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_027_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (167, 256) (21, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_027 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_027_b = true := by
  simp only [q5F_arc2_027_b, cellsOK, q5F_arc2_027_cell0, q5F_arc2_027_cell1, q5F_arc2_027_cell2, q5F_arc2_027_cell3, q5F_arc2_027_cell4, q5F_arc2_027_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
