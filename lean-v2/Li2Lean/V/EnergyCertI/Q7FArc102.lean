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

/-- Breakpoints of cells 84..89 of piece `arc1` (q = 7). -/
def q7F_arc1_014_b : List QF := [
  (51, 64), (205, 256), (103, 128), (207, 256),
  (13, 16), (105, 128), (53, 64)]

private theorem q7F_arc1_014_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (51, 64) (205, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_014_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (205, 256) (103, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_014_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (103, 128) (207, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_014_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (207, 256) (13, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_014_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (13, 16) (105, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_014_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (105, 128) (53, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_014 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_014_b = true := by
  simp only [q7F_arc1_014_b, cellsOK, q7F_arc1_014_cell0, q7F_arc1_014_cell1, q7F_arc1_014_cell2, q7F_arc1_014_cell3, q7F_arc1_014_cell4, q7F_arc1_014_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 90..95 of piece `arc1` (q = 7). -/
def q7F_arc1_015_b : List QF := [
  (53, 64), (213, 256), (107, 128), (215, 256),
  (27, 32), (109, 128), (55, 64)]

private theorem q7F_arc1_015_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (53, 64) (213, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_015_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (213, 256) (107, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_015_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (107, 128) (215, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_015_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (215, 256) (27, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_015_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (27, 32) (109, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_015_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (109, 128) (55, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_015 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_015_b = true := by
  simp only [q7F_arc1_015_b, cellsOK, q7F_arc1_015_cell0, q7F_arc1_015_cell1, q7F_arc1_015_cell2, q7F_arc1_015_cell3, q7F_arc1_015_cell4, q7F_arc1_015_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 96..101 of piece `arc1` (q = 7). -/
def q7F_arc1_016_b : List QF := [
  (55, 64), (221, 256), (111, 128), (7, 8),
  (113, 128), (57, 64), (115, 128)]

private theorem q7F_arc1_016_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (55, 64) (221, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_016_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (221, 256) (111, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_016_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (111, 128) (7, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_016_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (7, 8) (113, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_016_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (113, 128) (57, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_016_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (57, 64) (115, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_016 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_016_b = true := by
  simp only [q7F_arc1_016_b, cellsOK, q7F_arc1_016_cell0, q7F_arc1_016_cell1, q7F_arc1_016_cell2, q7F_arc1_016_cell3, q7F_arc1_016_cell4, q7F_arc1_016_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 102..107 of piece `arc1` (q = 7). -/
def q7F_arc1_017_b : List QF := [
  (115, 128), (29, 32), (117, 128), (59, 64),
  (119, 128), (15, 16), (121, 128)]

private theorem q7F_arc1_017_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (115, 128) (29, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_017_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (29, 32) (117, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_017_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (117, 128) (59, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_017_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (59, 64) (119, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_017_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (119, 128) (15, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_017_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (15, 16) (121, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_017 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_017_b = true := by
  simp only [q7F_arc1_017_b, cellsOK, q7F_arc1_017_cell0, q7F_arc1_017_cell1, q7F_arc1_017_cell2, q7F_arc1_017_cell3, q7F_arc1_017_cell4, q7F_arc1_017_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 108..113 of piece `arc1` (q = 7). -/
def q7F_arc1_018_b : List QF := [
  (121, 128), (61, 64), (123, 128), (31, 32),
  (125, 128), (63, 64), (127, 128)]

private theorem q7F_arc1_018_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (121, 128) (61, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_018_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (61, 64) (123, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_018_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (123, 128) (31, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_018_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (31, 32) (125, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_018_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (125, 128) (63, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_arc1_018_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (63, 64) (127, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2118 transcendental evaluations (field mode). -/
theorem q7F_arc1_018 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_018_b = true := by
  simp only [q7F_arc1_018_b, cellsOK, q7F_arc1_018_cell0, q7F_arc1_018_cell1, q7F_arc1_018_cell2, q7F_arc1_018_cell3, q7F_arc1_018_cell4, q7F_arc1_018_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 114..114 of piece `arc1` (q = 7). -/
def q7F_arc1_019_b : List QF := [
  (127, 128), (1, 1)]

private theorem q7F_arc1_019_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .arc1 (127, 128) (1, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 1 cells, about 353 transcendental evaluations (field mode). -/
theorem q7F_arc1_019 :
    cellsOK (fieldUB q7D 7 vLogRF .arc1) (kzQ 7) q7F_arc1_019_b = true := by
  simp only [q7F_arc1_019_b, cellsOK, q7F_arc1_019_cell0]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
