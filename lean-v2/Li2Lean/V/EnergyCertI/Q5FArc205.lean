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

/-- Breakpoints of cells 210..215 of piece `arc2` (q = 5). -/
def q5F_arc2_035_b : List QF := [
  (211, 256), (53, 64), (213, 256), (107, 128),
  (215, 256), (27, 32), (109, 128)]

private theorem q5F_arc2_035_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (211, 256) (53, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_035_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (53, 64) (213, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_035_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (213, 256) (107, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_035_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (107, 128) (215, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_035_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (215, 256) (27, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_035_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (27, 32) (109, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_035 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_035_b = true := by
  simp only [q5F_arc2_035_b, cellsOK, q5F_arc2_035_cell0, q5F_arc2_035_cell1, q5F_arc2_035_cell2, q5F_arc2_035_cell3, q5F_arc2_035_cell4, q5F_arc2_035_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 216..221 of piece `arc2` (q = 5). -/
def q5F_arc2_036_b : List QF := [
  (109, 128), (219, 256), (55, 64), (221, 256),
  (111, 128), (7, 8), (113, 128)]

private theorem q5F_arc2_036_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (109, 128) (219, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_036_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (219, 256) (55, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_036_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (55, 64) (221, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_036_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (221, 256) (111, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_036_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (111, 128) (7, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_036_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (7, 8) (113, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_036 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_036_b = true := by
  simp only [q5F_arc2_036_b, cellsOK, q5F_arc2_036_cell0, q5F_arc2_036_cell1, q5F_arc2_036_cell2, q5F_arc2_036_cell3, q5F_arc2_036_cell4, q5F_arc2_036_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 222..227 of piece `arc2` (q = 5). -/
def q5F_arc2_037_b : List QF := [
  (113, 128), (227, 256), (57, 64), (229, 256),
  (115, 128), (29, 32), (117, 128)]

private theorem q5F_arc2_037_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (113, 128) (227, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_037_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (227, 256) (57, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_037_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (57, 64) (229, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_037_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (229, 256) (115, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_037_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (115, 128) (29, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_037_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (29, 32) (117, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_037 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_037_b = true := by
  simp only [q5F_arc2_037_b, cellsOK, q5F_arc2_037_cell0, q5F_arc2_037_cell1, q5F_arc2_037_cell2, q5F_arc2_037_cell3, q5F_arc2_037_cell4, q5F_arc2_037_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 228..233 of piece `arc2` (q = 5). -/
def q5F_arc2_038_b : List QF := [
  (117, 128), (59, 64), (119, 128), (15, 16),
  (121, 128), (61, 64), (123, 128)]

private theorem q5F_arc2_038_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (117, 128) (59, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_038_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (59, 64) (119, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_038_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (119, 128) (15, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_038_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (15, 16) (121, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_038_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (121, 128) (61, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_038_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (61, 64) (123, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 6 cells, about 2166 transcendental evaluations (field mode). -/
theorem q5F_arc2_038 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_038_b = true := by
  simp only [q5F_arc2_038_b, cellsOK, q5F_arc2_038_cell0, q5F_arc2_038_cell1, q5F_arc2_038_cell2, q5F_arc2_038_cell3, q5F_arc2_038_cell4, q5F_arc2_038_cell5]
  all_goals decide +kernel

/-- Breakpoints of cells 234..238 of piece `arc2` (q = 5). -/
def q5F_arc2_039_b : List QF := [
  (123, 128), (31, 32), (125, 128), (63, 64),
  (127, 128), (1, 1)]

private theorem q5F_arc2_039_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (123, 128) (31, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_039_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (31, 32) (125, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_039_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (125, 128) (63, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_039_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (63, 64) (127, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc2_039_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc2 (127, 128) (1, 1)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 5 cells, about 1805 transcendental evaluations (field mode). -/
theorem q5F_arc2_039 :
    cellsOK (fieldUB q5D 5 vLogRF .arc2) (kzQ 5) q5F_arc2_039_b = true := by
  simp only [q5F_arc2_039_b, cellsOK, q5F_arc2_039_cell0, q5F_arc2_039_cell1, q5F_arc2_039_cell2, q5F_arc2_039_cell3, q5F_arc2_039_cell4]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
