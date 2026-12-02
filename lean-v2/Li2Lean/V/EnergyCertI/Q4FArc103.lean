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

public import Li2Lean.V.EnergyCertI.Q4Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 126..131 of piece `arc1` (q = 4). -/
def q4F_arc1_021_b : List QF := [
  (227, 256), (57, 64), (229, 256), (115, 128),
  (29, 32), (117, 128), (235, 256)]

private theorem root088_m3_q4F_arc1_021_cell000 :
    qlt (227, 256) (57, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (227, 256) (57, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_021_cell001 :
    qlt (57, 64) (229, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (57, 64) (229, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_021_cell002 :
    qlt (229, 256) (115, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (229, 256) (115, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_021_cell003 :
    qlt (115, 128) (29, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (115, 128) (29, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_021_cell004 :
    qlt (29, 32) (117, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (29, 32) (117, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_021_cell005 :
    qlt (117, 128) (235, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (117, 128) (235, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_021 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_021_b = true := by
  simp only [q4F_arc1_021_b, cellsOK, root088_m3_q4F_arc1_021_cell000.1, root088_m3_q4F_arc1_021_cell000.2, root088_m3_q4F_arc1_021_cell001.1, root088_m3_q4F_arc1_021_cell001.2, root088_m3_q4F_arc1_021_cell002.1, root088_m3_q4F_arc1_021_cell002.2, root088_m3_q4F_arc1_021_cell003.1, root088_m3_q4F_arc1_021_cell003.2, root088_m3_q4F_arc1_021_cell004.1, root088_m3_q4F_arc1_021_cell004.2, root088_m3_q4F_arc1_021_cell005.1, root088_m3_q4F_arc1_021_cell005.2, Bool.true_and]

/-- Breakpoints of cells 132..137 of piece `arc1` (q = 4). -/
def q4F_arc1_022_b : List QF := [
  (235, 256), (59, 64), (237, 256), (119, 128),
  (15, 16), (121, 128), (61, 64)]

private theorem root088_m3_q4F_arc1_022_cell000 :
    qlt (235, 256) (59, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (235, 256) (59, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_022_cell001 :
    qlt (59, 64) (237, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (59, 64) (237, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_022_cell002 :
    qlt (237, 256) (119, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (237, 256) (119, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_022_cell003 :
    qlt (119, 128) (15, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (119, 128) (15, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_022_cell004 :
    qlt (15, 16) (121, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (15, 16) (121, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_022_cell005 :
    qlt (121, 128) (61, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (121, 128) (61, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_022 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_022_b = true := by
  simp only [q4F_arc1_022_b, cellsOK, root088_m3_q4F_arc1_022_cell000.1, root088_m3_q4F_arc1_022_cell000.2, root088_m3_q4F_arc1_022_cell001.1, root088_m3_q4F_arc1_022_cell001.2, root088_m3_q4F_arc1_022_cell002.1, root088_m3_q4F_arc1_022_cell002.2, root088_m3_q4F_arc1_022_cell003.1, root088_m3_q4F_arc1_022_cell003.2, root088_m3_q4F_arc1_022_cell004.1, root088_m3_q4F_arc1_022_cell004.2, root088_m3_q4F_arc1_022_cell005.1, root088_m3_q4F_arc1_022_cell005.2, Bool.true_and]

/-- Breakpoints of cells 138..143 of piece `arc1` (q = 4). -/
def q4F_arc1_023_b : List QF := [
  (61, 64), (123, 128), (31, 32), (125, 128),
  (63, 64), (127, 128), (1, 1)]

private theorem root088_m3_q4F_arc1_023_cell000 :
    qlt (61, 64) (123, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (61, 64) (123, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_023_cell001 :
    qlt (123, 128) (31, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (123, 128) (31, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_023_cell002 :
    qlt (31, 32) (125, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (31, 32) (125, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_023_cell003 :
    qlt (125, 128) (63, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (125, 128) (63, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_023_cell004 :
    qlt (63, 64) (127, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (63, 64) (127, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_023_cell005 :
    qlt (127, 128) (1, 1) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (127, 128) (1, 1)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_023 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_023_b = true := by
  simp only [q4F_arc1_023_b, cellsOK, root088_m3_q4F_arc1_023_cell000.1, root088_m3_q4F_arc1_023_cell000.2, root088_m3_q4F_arc1_023_cell001.1, root088_m3_q4F_arc1_023_cell001.2, root088_m3_q4F_arc1_023_cell002.1, root088_m3_q4F_arc1_023_cell002.2, root088_m3_q4F_arc1_023_cell003.1, root088_m3_q4F_arc1_023_cell003.2, root088_m3_q4F_arc1_023_cell004.1, root088_m3_q4F_arc1_023_cell004.2, root088_m3_q4F_arc1_023_cell005.1, root088_m3_q4F_arc1_023_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
