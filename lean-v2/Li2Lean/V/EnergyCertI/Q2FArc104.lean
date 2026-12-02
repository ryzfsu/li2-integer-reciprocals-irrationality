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

/-- Breakpoints of cells 168..173 of piece `arc1` (q = 2). -/
def q2F_arc1_028_b : List QF := [
  (239, 256), (15, 16), (241, 256), (121, 128),
  (243, 256), (61, 64), (245, 256)]

private theorem root088_m3_q2F_arc1_028_cell000 :
    qlt (239, 256) (15, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (239, 256) (15, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_028_cell001 :
    qlt (15, 16) (241, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (15, 16) (241, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_028_cell002 :
    qlt (241, 256) (121, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (241, 256) (121, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_028_cell003 :
    qlt (121, 128) (243, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (121, 128) (243, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_028_cell004 :
    qlt (243, 256) (61, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (243, 256) (61, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_028_cell005 :
    qlt (61, 64) (245, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (61, 64) (245, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_028 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_028_b = true := by
  simp only [q2F_arc1_028_b, cellsOK, root088_m3_q2F_arc1_028_cell000.1, root088_m3_q2F_arc1_028_cell000.2, root088_m3_q2F_arc1_028_cell001.1, root088_m3_q2F_arc1_028_cell001.2, root088_m3_q2F_arc1_028_cell002.1, root088_m3_q2F_arc1_028_cell002.2, root088_m3_q2F_arc1_028_cell003.1, root088_m3_q2F_arc1_028_cell003.2, root088_m3_q2F_arc1_028_cell004.1, root088_m3_q2F_arc1_028_cell004.2, root088_m3_q2F_arc1_028_cell005.1, root088_m3_q2F_arc1_028_cell005.2, Bool.true_and]

/-- Breakpoints of cells 174..179 of piece `arc1` (q = 2). -/
def q2F_arc1_029_b : List QF := [
  (245, 256), (123, 128), (247, 256), (31, 32),
  (249, 256), (125, 128), (251, 256)]

private theorem root088_m3_q2F_arc1_029_cell000 :
    qlt (245, 256) (123, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (245, 256) (123, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_029_cell001 :
    qlt (123, 128) (247, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (123, 128) (247, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_029_cell002 :
    qlt (247, 256) (31, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (247, 256) (31, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_029_cell003 :
    qlt (31, 32) (249, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (31, 32) (249, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_029_cell004 :
    qlt (249, 256) (125, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (249, 256) (125, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_029_cell005 :
    qlt (125, 128) (251, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (125, 128) (251, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_029 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_029_b = true := by
  simp only [q2F_arc1_029_b, cellsOK, root088_m3_q2F_arc1_029_cell000.1, root088_m3_q2F_arc1_029_cell000.2, root088_m3_q2F_arc1_029_cell001.1, root088_m3_q2F_arc1_029_cell001.2, root088_m3_q2F_arc1_029_cell002.1, root088_m3_q2F_arc1_029_cell002.2, root088_m3_q2F_arc1_029_cell003.1, root088_m3_q2F_arc1_029_cell003.2, root088_m3_q2F_arc1_029_cell004.1, root088_m3_q2F_arc1_029_cell004.2, root088_m3_q2F_arc1_029_cell005.1, root088_m3_q2F_arc1_029_cell005.2, Bool.true_and]

/-- Breakpoints of cells 180..184 of piece `arc1` (q = 2). -/
def q2F_arc1_030_b : List QF := [
  (251, 256), (63, 64), (253, 256), (127, 128),
  (255, 256), (1, 1)]

private theorem root088_m3_q2F_arc1_030_cell000 :
    qlt (251, 256) (63, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (251, 256) (63, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_030_cell001 :
    qlt (63, 64) (253, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (63, 64) (253, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_030_cell002 :
    qlt (253, 256) (127, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (253, 256) (127, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_030_cell003 :
    qlt (127, 128) (255, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (127, 128) (255, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_030_cell004 :
    qlt (255, 256) (1, 1) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (255, 256) (1, 1)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 5 cells, about 1865 transcendental evaluations (field mode). -/
theorem q2F_arc1_030 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_030_b = true := by
  simp only [q2F_arc1_030_b, cellsOK, root088_m3_q2F_arc1_030_cell000.1, root088_m3_q2F_arc1_030_cell000.2, root088_m3_q2F_arc1_030_cell001.1, root088_m3_q2F_arc1_030_cell001.2, root088_m3_q2F_arc1_030_cell002.1, root088_m3_q2F_arc1_030_cell002.2, root088_m3_q2F_arc1_030_cell003.1, root088_m3_q2F_arc1_030_cell003.2, root088_m3_q2F_arc1_030_cell004.1, root088_m3_q2F_arc1_030_cell004.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
