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

/-- Breakpoints of cells 0..5 of piece `arc2` (q = 5). -/
def q5F_arc2_000_b : List QF := [
  (0, 1), (1, 256), (1, 128), (3, 256),
  (1, 64), (5, 256), (3, 128)]

private theorem q5F_arc2_000_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (0, 1) (1, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_000_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 256) (1, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_000_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 128) (3, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_000_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (3, 256) (1, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_000_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 64) (5, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_000_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (5, 256) (3, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_000 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_000_b = true := by
  simp only [q5F_arc2_000_b, cellsOK, q5F_arc2_000_cell0, q5F_arc2_000_cell1, q5F_arc2_000_cell2, q5F_arc2_000_cell3, q5F_arc2_000_cell4, q5F_arc2_000_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 6..11 of piece `arc2` (q = 5). -/
def q5F_arc2_001_b : List QF := [
  (3, 128), (7, 256), (1, 32), (9, 256),
  (5, 128), (11, 256), (3, 64)]

private theorem q5F_arc2_001_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (3, 128) (7, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_001_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (7, 256) (1, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_001_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 32) (9, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_001_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (9, 256) (5, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_001_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (5, 128) (11, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_001_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (11, 256) (3, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_001 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_001_b = true := by
  simp only [q5F_arc2_001_b, cellsOK, q5F_arc2_001_cell0, q5F_arc2_001_cell1, q5F_arc2_001_cell2, q5F_arc2_001_cell3, q5F_arc2_001_cell4, q5F_arc2_001_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 12..17 of piece `arc2` (q = 5). -/
def q5F_arc2_002_b : List QF := [
  (3, 64), (13, 256), (7, 128), (15, 256),
  (1, 16), (17, 256), (9, 128)]

private theorem q5F_arc2_002_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (3, 64) (13, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_002_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (13, 256) (7, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_002_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (7, 128) (15, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_002_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (15, 256) (1, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_002_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 16) (17, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_002_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (17, 256) (9, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_002 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_002_b = true := by
  simp only [q5F_arc2_002_b, cellsOK, q5F_arc2_002_cell0, q5F_arc2_002_cell1, q5F_arc2_002_cell2, q5F_arc2_002_cell3, q5F_arc2_002_cell4, q5F_arc2_002_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 18..23 of piece `arc2` (q = 5). -/
def q5F_arc2_003_b : List QF := [
  (9, 128), (19, 256), (5, 64), (21, 256),
  (11, 128), (23, 256), (3, 32)]

private theorem q5F_arc2_003_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (9, 128) (19, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_003_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (19, 256) (5, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_003_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (5, 64) (21, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_003_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (21, 256) (11, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_003_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (11, 128) (23, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_003_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (23, 256) (3, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_003 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_003_b = true := by
  simp only [q5F_arc2_003_b, cellsOK, q5F_arc2_003_cell0, q5F_arc2_003_cell1, q5F_arc2_003_cell2, q5F_arc2_003_cell3, q5F_arc2_003_cell4, q5F_arc2_003_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 24..29 of piece `arc2` (q = 5). -/
def q5F_arc2_004_b : List QF := [
  (3, 32), (25, 256), (13, 128), (27, 256),
  (7, 64), (29, 256), (15, 128)]

private theorem q5F_arc2_004_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (3, 32) (25, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_004_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (25, 256) (13, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_004_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (13, 128) (27, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_004_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (27, 256) (7, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_004_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (7, 64) (29, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_004_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (29, 256) (15, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_004 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_004_b = true := by
  simp only [q5F_arc2_004_b, cellsOK, q5F_arc2_004_cell0, q5F_arc2_004_cell1, q5F_arc2_004_cell2, q5F_arc2_004_cell3, q5F_arc2_004_cell4, q5F_arc2_004_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 30..35 of piece `arc2` (q = 5). -/
def q5F_arc2_005_b : List QF := [
  (15, 128), (31, 256), (1, 8), (33, 256),
  (17, 128), (35, 256), (9, 64)]

private theorem q5F_arc2_005_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (15, 128) (31, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_005_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (31, 256) (1, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_005_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (1, 8) (33, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_005_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (33, 256) (17, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_005_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (17, 128) (35, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_005_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (35, 256) (9, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_005 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_005_b = true := by
  simp only [q5F_arc2_005_b, cellsOK, q5F_arc2_005_cell0, q5F_arc2_005_cell1, q5F_arc2_005_cell2, q5F_arc2_005_cell3, q5F_arc2_005_cell4, q5F_arc2_005_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 36..41 of piece `arc2` (q = 5). -/
def q5F_arc2_006_b : List QF := [
  (9, 64), (37, 256), (19, 128), (39, 256),
  (5, 32), (41, 256), (21, 128)]

private theorem q5F_arc2_006_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (9, 64) (37, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_006_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (37, 256) (19, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_006_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (19, 128) (39, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_006_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (39, 256) (5, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_006_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (5, 32) (41, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_006_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (41, 256) (21, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_006 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_006_b = true := by
  simp only [q5F_arc2_006_b, cellsOK, q5F_arc2_006_cell0, q5F_arc2_006_cell1, q5F_arc2_006_cell2, q5F_arc2_006_cell3, q5F_arc2_006_cell4, q5F_arc2_006_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
