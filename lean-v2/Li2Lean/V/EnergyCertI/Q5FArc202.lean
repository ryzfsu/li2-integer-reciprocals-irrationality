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

/-- Breakpoints of cells 84..89 of piece `arc2` (q = 5). -/
def q5F_arc2_014_b : List QF := [
  (21, 64), (85, 256), (43, 128), (87, 256),
  (11, 32), (89, 256), (45, 128)]

private theorem q5F_arc2_014_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (21, 64) (85, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_014_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (85, 256) (43, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_014_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (43, 128) (87, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_014_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (87, 256) (11, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_014_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (11, 32) (89, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_014_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (89, 256) (45, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_014 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_014_b = true := by
  simp only [q5F_arc2_014_b, cellsOK, q5F_arc2_014_cell0, q5F_arc2_014_cell1, q5F_arc2_014_cell2, q5F_arc2_014_cell3, q5F_arc2_014_cell4, q5F_arc2_014_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 90..95 of piece `arc2` (q = 5). -/
def q5F_arc2_015_b : List QF := [
  (45, 128), (91, 256), (23, 64), (93, 256),
  (47, 128), (95, 256), (3, 8)]

private theorem q5F_arc2_015_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (45, 128) (91, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_015_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (91, 256) (23, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_015_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (23, 64) (93, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_015_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (93, 256) (47, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_015_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (47, 128) (95, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_015_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (95, 256) (3, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_015 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_015_b = true := by
  simp only [q5F_arc2_015_b, cellsOK, q5F_arc2_015_cell0, q5F_arc2_015_cell1, q5F_arc2_015_cell2, q5F_arc2_015_cell3, q5F_arc2_015_cell4, q5F_arc2_015_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 96..101 of piece `arc2` (q = 5). -/
def q5F_arc2_016_b : List QF := [
  (3, 8), (97, 256), (49, 128), (99, 256),
  (25, 64), (101, 256), (51, 128)]

private theorem q5F_arc2_016_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (3, 8) (97, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_016_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (97, 256) (49, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_016_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (49, 128) (99, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_016_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (99, 256) (25, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_016_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (25, 64) (101, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_016_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (101, 256) (51, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_016 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_016_b = true := by
  simp only [q5F_arc2_016_b, cellsOK, q5F_arc2_016_cell0, q5F_arc2_016_cell1, q5F_arc2_016_cell2, q5F_arc2_016_cell3, q5F_arc2_016_cell4, q5F_arc2_016_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 102..107 of piece `arc2` (q = 5). -/
def q5F_arc2_017_b : List QF := [
  (51, 128), (103, 256), (13, 32), (105, 256),
  (53, 128), (107, 256), (27, 64)]

private theorem q5F_arc2_017_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (51, 128) (103, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_017_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (103, 256) (13, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_017_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (13, 32) (105, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_017_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (105, 256) (53, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_017_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (53, 128) (107, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_017_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (107, 256) (27, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_017 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_017_b = true := by
  simp only [q5F_arc2_017_b, cellsOK, q5F_arc2_017_cell0, q5F_arc2_017_cell1, q5F_arc2_017_cell2, q5F_arc2_017_cell3, q5F_arc2_017_cell4, q5F_arc2_017_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 108..113 of piece `arc2` (q = 5). -/
def q5F_arc2_018_b : List QF := [
  (27, 64), (109, 256), (55, 128), (111, 256),
  (7, 16), (113, 256), (57, 128)]

private theorem q5F_arc2_018_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (27, 64) (109, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_018_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (109, 256) (55, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_018_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (55, 128) (111, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_018_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (111, 256) (7, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_018_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (7, 16) (113, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_018_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (113, 256) (57, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_018 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_018_b = true := by
  simp only [q5F_arc2_018_b, cellsOK, q5F_arc2_018_cell0, q5F_arc2_018_cell1, q5F_arc2_018_cell2, q5F_arc2_018_cell3, q5F_arc2_018_cell4, q5F_arc2_018_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 114..119 of piece `arc2` (q = 5). -/
def q5F_arc2_019_b : List QF := [
  (57, 128), (115, 256), (29, 64), (117, 256),
  (59, 128), (119, 256), (15, 32)]

private theorem q5F_arc2_019_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (57, 128) (115, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_019_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (115, 256) (29, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_019_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (29, 64) (117, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_019_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (117, 256) (59, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_019_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (59, 128) (119, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_019_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (119, 256) (15, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_019 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_019_b = true := by
  simp only [q5F_arc2_019_b, cellsOK, q5F_arc2_019_cell0, q5F_arc2_019_cell1, q5F_arc2_019_cell2, q5F_arc2_019_cell3, q5F_arc2_019_cell4, q5F_arc2_019_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 120..125 of piece `arc2` (q = 5). -/
def q5F_arc2_020_b : List QF := [
  (15, 32), (121, 256), (61, 128), (123, 256),
  (31, 64), (125, 256), (63, 128)]

private theorem q5F_arc2_020_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (15, 32) (121, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_020_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (121, 256) (61, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_020_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (61, 128) (123, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_020_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (123, 256) (31, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_020_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (31, 64) (125, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_020_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (125, 256) (63, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_020 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_020_b = true := by
  simp only [q5F_arc2_020_b, cellsOK, q5F_arc2_020_cell0, q5F_arc2_020_cell1, q5F_arc2_020_cell2, q5F_arc2_020_cell3, q5F_arc2_020_cell4, q5F_arc2_020_cell5]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
