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

/-- Breakpoints of cells 0..5 of piece `arc1` (q = 5). -/
def q5F_arc1_000_b : List QF := [
  (0, 1), (1, 4), (5, 16), (3, 8),
  (13, 32), (27, 64), (7, 16)]

private theorem q5F_arc1_000_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (0, 1) (1, 4)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_000_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (1, 4) (5, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_000_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (5, 16) (3, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_000_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (3, 8) (13, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_000_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (13, 32) (27, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_000_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (27, 64) (7, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_000 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_000_b = true := by
  simp only [q5F_arc1_000_b, cellsOK, q5F_arc1_000_cell0, q5F_arc1_000_cell1, q5F_arc1_000_cell2, q5F_arc1_000_cell3, q5F_arc1_000_cell4, q5F_arc1_000_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 6..11 of piece `arc1` (q = 5). -/
def q5F_arc1_001_b : List QF := [
  (7, 16), (57, 128), (29, 64), (59, 128),
  (119, 256), (15, 32), (121, 256)]

private theorem q5F_arc1_001_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (7, 16) (57, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_001_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (57, 128) (29, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_001_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (29, 64) (59, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_001_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (59, 128) (119, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_001_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (119, 256) (15, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_001_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (15, 32) (121, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_001 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_001_b = true := by
  simp only [q5F_arc1_001_b, cellsOK, q5F_arc1_001_cell0, q5F_arc1_001_cell1, q5F_arc1_001_cell2, q5F_arc1_001_cell3, q5F_arc1_001_cell4, q5F_arc1_001_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 12..17 of piece `arc1` (q = 5). -/
def q5F_arc1_002_b : List QF := [
  (121, 256), (61, 128), (123, 256), (31, 64),
  (125, 256), (63, 128), (127, 256)]

private theorem q5F_arc1_002_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (121, 256) (61, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_002_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (61, 128) (123, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_002_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (123, 256) (31, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_002_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (31, 64) (125, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_002_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (125, 256) (63, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_002_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (63, 128) (127, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_002 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_002_b = true := by
  simp only [q5F_arc1_002_b, cellsOK, q5F_arc1_002_cell0, q5F_arc1_002_cell1, q5F_arc1_002_cell2, q5F_arc1_002_cell3, q5F_arc1_002_cell4, q5F_arc1_002_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 18..23 of piece `arc1` (q = 5). -/
def q5F_arc1_003_b : List QF := [
  (127, 256), (1, 2), (129, 256), (65, 128),
  (131, 256), (33, 64), (133, 256)]

private theorem q5F_arc1_003_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (127, 256) (1, 2)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_003_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (1, 2) (129, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_003_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (129, 256) (65, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_003_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (65, 128) (131, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_003_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (131, 256) (33, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_003_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (33, 64) (133, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_003 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_003_b = true := by
  simp only [q5F_arc1_003_b, cellsOK, q5F_arc1_003_cell0, q5F_arc1_003_cell1, q5F_arc1_003_cell2, q5F_arc1_003_cell3, q5F_arc1_003_cell4, q5F_arc1_003_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 24..29 of piece `arc1` (q = 5). -/
def q5F_arc1_004_b : List QF := [
  (133, 256), (67, 128), (135, 256), (17, 32),
  (137, 256), (69, 128), (139, 256)]

private theorem q5F_arc1_004_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (133, 256) (67, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_004_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (67, 128) (135, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_004_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (135, 256) (17, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_004_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (17, 32) (137, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_004_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (137, 256) (69, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_004_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (69, 128) (139, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_004 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_004_b = true := by
  simp only [q5F_arc1_004_b, cellsOK, q5F_arc1_004_cell0, q5F_arc1_004_cell1, q5F_arc1_004_cell2, q5F_arc1_004_cell3, q5F_arc1_004_cell4, q5F_arc1_004_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 30..35 of piece `arc1` (q = 5). -/
def q5F_arc1_005_b : List QF := [
  (139, 256), (35, 64), (141, 256), (71, 128),
  (143, 256), (9, 16), (145, 256)]

private theorem q5F_arc1_005_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (139, 256) (35, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_005_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (35, 64) (141, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_005_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (141, 256) (71, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_005_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (71, 128) (143, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_005_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (143, 256) (9, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_005_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (9, 16) (145, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_005 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_005_b = true := by
  simp only [q5F_arc1_005_b, cellsOK, q5F_arc1_005_cell0, q5F_arc1_005_cell1, q5F_arc1_005_cell2, q5F_arc1_005_cell3, q5F_arc1_005_cell4, q5F_arc1_005_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 36..41 of piece `arc1` (q = 5). -/
def q5F_arc1_006_b : List QF := [
  (145, 256), (73, 128), (147, 256), (37, 64),
  (149, 256), (75, 128), (151, 256)]

private theorem q5F_arc1_006_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (145, 256) (73, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_006_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (73, 128) (147, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_006_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (147, 256) (37, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_006_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (37, 64) (149, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_006_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (149, 256) (75, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_006_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (75, 128) (151, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc1_006 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_006_b = true := by
  simp only [q5F_arc1_006_b, cellsOK, q5F_arc1_006_cell0, q5F_arc1_006_cell1, q5F_arc1_006_cell2, q5F_arc1_006_cell3, q5F_arc1_006_cell4, q5F_arc1_006_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
