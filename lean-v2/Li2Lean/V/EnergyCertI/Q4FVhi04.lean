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

/-- Breakpoints of cells 280..289 of piece `vhi` (q = 4). -/
def q4F_vhi_028_b : List QF := [
  (131, 160), (1049, 1280), (105, 128), (1051, 1280),
  (263, 320), (1053, 1280), (527, 640), (211, 256),
  (33, 40), (1057, 1280), (529, 640)]

private theorem root088_m3_q4F_vhi_028_cell000 :
    qlt (131, 160) (1049, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (131, 160) (1049, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell001 :
    qlt (1049, 1280) (105, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1049, 1280) (105, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell002 :
    qlt (105, 128) (1051, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (105, 128) (1051, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell003 :
    qlt (1051, 1280) (263, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1051, 1280) (263, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell004 :
    qlt (263, 320) (1053, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (263, 320) (1053, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell005 :
    qlt (1053, 1280) (527, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1053, 1280) (527, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell006 :
    qlt (527, 640) (211, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (527, 640) (211, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell007 :
    qlt (211, 256) (33, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (211, 256) (33, 40)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell008 :
    qlt (33, 40) (1057, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (33, 40) (1057, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_028_cell009 :
    qlt (1057, 1280) (529, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1057, 1280) (529, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_028 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_028_b = true := by
  simp only [q4F_vhi_028_b, cellsOK, root088_m3_q4F_vhi_028_cell000.1, root088_m3_q4F_vhi_028_cell000.2, root088_m3_q4F_vhi_028_cell001.1, root088_m3_q4F_vhi_028_cell001.2, root088_m3_q4F_vhi_028_cell002.1, root088_m3_q4F_vhi_028_cell002.2, root088_m3_q4F_vhi_028_cell003.1, root088_m3_q4F_vhi_028_cell003.2, root088_m3_q4F_vhi_028_cell004.1, root088_m3_q4F_vhi_028_cell004.2, root088_m3_q4F_vhi_028_cell005.1, root088_m3_q4F_vhi_028_cell005.2, root088_m3_q4F_vhi_028_cell006.1, root088_m3_q4F_vhi_028_cell006.2, root088_m3_q4F_vhi_028_cell007.1, root088_m3_q4F_vhi_028_cell007.2, root088_m3_q4F_vhi_028_cell008.1, root088_m3_q4F_vhi_028_cell008.2, root088_m3_q4F_vhi_028_cell009.1, root088_m3_q4F_vhi_028_cell009.2, Bool.true_and]

/-- Breakpoints of cells 290..299 of piece `vhi` (q = 4). -/
def q4F_vhi_029_b : List QF := [
  (529, 640), (1059, 1280), (53, 64), (1061, 1280),
  (531, 640), (1063, 1280), (133, 160), (213, 256),
  (533, 640), (1067, 1280), (267, 320)]

private theorem root088_m3_q4F_vhi_029_cell000 :
    qlt (529, 640) (1059, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (529, 640) (1059, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell001 :
    qlt (1059, 1280) (53, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1059, 1280) (53, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell002 :
    qlt (53, 64) (1061, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (53, 64) (1061, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell003 :
    qlt (1061, 1280) (531, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1061, 1280) (531, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell004 :
    qlt (531, 640) (1063, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (531, 640) (1063, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell005 :
    qlt (1063, 1280) (133, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1063, 1280) (133, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell006 :
    qlt (133, 160) (213, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (133, 160) (213, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell007 :
    qlt (213, 256) (533, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (213, 256) (533, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell008 :
    qlt (533, 640) (1067, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (533, 640) (1067, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_029_cell009 :
    qlt (1067, 1280) (267, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1067, 1280) (267, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_029 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_029_b = true := by
  simp only [q4F_vhi_029_b, cellsOK, root088_m3_q4F_vhi_029_cell000.1, root088_m3_q4F_vhi_029_cell000.2, root088_m3_q4F_vhi_029_cell001.1, root088_m3_q4F_vhi_029_cell001.2, root088_m3_q4F_vhi_029_cell002.1, root088_m3_q4F_vhi_029_cell002.2, root088_m3_q4F_vhi_029_cell003.1, root088_m3_q4F_vhi_029_cell003.2, root088_m3_q4F_vhi_029_cell004.1, root088_m3_q4F_vhi_029_cell004.2, root088_m3_q4F_vhi_029_cell005.1, root088_m3_q4F_vhi_029_cell005.2, root088_m3_q4F_vhi_029_cell006.1, root088_m3_q4F_vhi_029_cell006.2, root088_m3_q4F_vhi_029_cell007.1, root088_m3_q4F_vhi_029_cell007.2, root088_m3_q4F_vhi_029_cell008.1, root088_m3_q4F_vhi_029_cell008.2, root088_m3_q4F_vhi_029_cell009.1, root088_m3_q4F_vhi_029_cell009.2, Bool.true_and]

/-- Breakpoints of cells 300..309 of piece `vhi` (q = 4). -/
def q4F_vhi_030_b : List QF := [
  (267, 320), (1069, 1280), (107, 128), (1071, 1280),
  (67, 80), (1073, 1280), (537, 640), (215, 256),
  (269, 320), (1077, 1280), (539, 640)]

private theorem root088_m3_q4F_vhi_030_cell000 :
    qlt (267, 320) (1069, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (267, 320) (1069, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell001 :
    qlt (1069, 1280) (107, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1069, 1280) (107, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell002 :
    qlt (107, 128) (1071, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (107, 128) (1071, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell003 :
    qlt (1071, 1280) (67, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1071, 1280) (67, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell004 :
    qlt (67, 80) (1073, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (67, 80) (1073, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell005 :
    qlt (1073, 1280) (537, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1073, 1280) (537, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell006 :
    qlt (537, 640) (215, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (537, 640) (215, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell007 :
    qlt (215, 256) (269, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (215, 256) (269, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell008 :
    qlt (269, 320) (1077, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (269, 320) (1077, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_030_cell009 :
    qlt (1077, 1280) (539, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1077, 1280) (539, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_030 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_030_b = true := by
  simp only [q4F_vhi_030_b, cellsOK, root088_m3_q4F_vhi_030_cell000.1, root088_m3_q4F_vhi_030_cell000.2, root088_m3_q4F_vhi_030_cell001.1, root088_m3_q4F_vhi_030_cell001.2, root088_m3_q4F_vhi_030_cell002.1, root088_m3_q4F_vhi_030_cell002.2, root088_m3_q4F_vhi_030_cell003.1, root088_m3_q4F_vhi_030_cell003.2, root088_m3_q4F_vhi_030_cell004.1, root088_m3_q4F_vhi_030_cell004.2, root088_m3_q4F_vhi_030_cell005.1, root088_m3_q4F_vhi_030_cell005.2, root088_m3_q4F_vhi_030_cell006.1, root088_m3_q4F_vhi_030_cell006.2, root088_m3_q4F_vhi_030_cell007.1, root088_m3_q4F_vhi_030_cell007.2, root088_m3_q4F_vhi_030_cell008.1, root088_m3_q4F_vhi_030_cell008.2, root088_m3_q4F_vhi_030_cell009.1, root088_m3_q4F_vhi_030_cell009.2, Bool.true_and]

/-- Breakpoints of cells 310..319 of piece `vhi` (q = 4). -/
def q4F_vhi_031_b : List QF := [
  (539, 640), (1079, 1280), (27, 32), (1081, 1280),
  (541, 640), (1083, 1280), (271, 320), (217, 256),
  (543, 640), (1087, 1280), (17, 20)]

private theorem root088_m3_q4F_vhi_031_cell000 :
    qlt (539, 640) (1079, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (539, 640) (1079, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell001 :
    qlt (1079, 1280) (27, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1079, 1280) (27, 32)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell002 :
    qlt (27, 32) (1081, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (27, 32) (1081, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell003 :
    qlt (1081, 1280) (541, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1081, 1280) (541, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell004 :
    qlt (541, 640) (1083, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (541, 640) (1083, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell005 :
    qlt (1083, 1280) (271, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1083, 1280) (271, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell006 :
    qlt (271, 320) (217, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (271, 320) (217, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell007 :
    qlt (217, 256) (543, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (217, 256) (543, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell008 :
    qlt (543, 640) (1087, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (543, 640) (1087, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_031_cell009 :
    qlt (1087, 1280) (17, 20) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1087, 1280) (17, 20)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_031 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_031_b = true := by
  simp only [q4F_vhi_031_b, cellsOK, root088_m3_q4F_vhi_031_cell000.1, root088_m3_q4F_vhi_031_cell000.2, root088_m3_q4F_vhi_031_cell001.1, root088_m3_q4F_vhi_031_cell001.2, root088_m3_q4F_vhi_031_cell002.1, root088_m3_q4F_vhi_031_cell002.2, root088_m3_q4F_vhi_031_cell003.1, root088_m3_q4F_vhi_031_cell003.2, root088_m3_q4F_vhi_031_cell004.1, root088_m3_q4F_vhi_031_cell004.2, root088_m3_q4F_vhi_031_cell005.1, root088_m3_q4F_vhi_031_cell005.2, root088_m3_q4F_vhi_031_cell006.1, root088_m3_q4F_vhi_031_cell006.2, root088_m3_q4F_vhi_031_cell007.1, root088_m3_q4F_vhi_031_cell007.2, root088_m3_q4F_vhi_031_cell008.1, root088_m3_q4F_vhi_031_cell008.2, root088_m3_q4F_vhi_031_cell009.1, root088_m3_q4F_vhi_031_cell009.2, Bool.true_and]

/-- Breakpoints of cells 320..329 of piece `vhi` (q = 4). -/
def q4F_vhi_032_b : List QF := [
  (17, 20), (1089, 1280), (109, 128), (1091, 1280),
  (273, 320), (1093, 1280), (547, 640), (219, 256),
  (137, 160), (1097, 1280), (549, 640)]

private theorem root088_m3_q4F_vhi_032_cell000 :
    qlt (17, 20) (1089, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (17, 20) (1089, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell001 :
    qlt (1089, 1280) (109, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1089, 1280) (109, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell002 :
    qlt (109, 128) (1091, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (109, 128) (1091, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell003 :
    qlt (1091, 1280) (273, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1091, 1280) (273, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell004 :
    qlt (273, 320) (1093, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (273, 320) (1093, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell005 :
    qlt (1093, 1280) (547, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1093, 1280) (547, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell006 :
    qlt (547, 640) (219, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (547, 640) (219, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell007 :
    qlt (219, 256) (137, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (219, 256) (137, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell008 :
    qlt (137, 160) (1097, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (137, 160) (1097, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_032_cell009 :
    qlt (1097, 1280) (549, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1097, 1280) (549, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_032 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_032_b = true := by
  simp only [q4F_vhi_032_b, cellsOK, root088_m3_q4F_vhi_032_cell000.1, root088_m3_q4F_vhi_032_cell000.2, root088_m3_q4F_vhi_032_cell001.1, root088_m3_q4F_vhi_032_cell001.2, root088_m3_q4F_vhi_032_cell002.1, root088_m3_q4F_vhi_032_cell002.2, root088_m3_q4F_vhi_032_cell003.1, root088_m3_q4F_vhi_032_cell003.2, root088_m3_q4F_vhi_032_cell004.1, root088_m3_q4F_vhi_032_cell004.2, root088_m3_q4F_vhi_032_cell005.1, root088_m3_q4F_vhi_032_cell005.2, root088_m3_q4F_vhi_032_cell006.1, root088_m3_q4F_vhi_032_cell006.2, root088_m3_q4F_vhi_032_cell007.1, root088_m3_q4F_vhi_032_cell007.2, root088_m3_q4F_vhi_032_cell008.1, root088_m3_q4F_vhi_032_cell008.2, root088_m3_q4F_vhi_032_cell009.1, root088_m3_q4F_vhi_032_cell009.2, Bool.true_and]

/-- Breakpoints of cells 330..339 of piece `vhi` (q = 4). -/
def q4F_vhi_033_b : List QF := [
  (549, 640), (1099, 1280), (55, 64), (1101, 1280),
  (551, 640), (1103, 1280), (69, 80), (221, 256),
  (553, 640), (1107, 1280), (277, 320)]

private theorem root088_m3_q4F_vhi_033_cell000 :
    qlt (549, 640) (1099, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (549, 640) (1099, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell001 :
    qlt (1099, 1280) (55, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1099, 1280) (55, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell002 :
    qlt (55, 64) (1101, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (55, 64) (1101, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell003 :
    qlt (1101, 1280) (551, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1101, 1280) (551, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell004 :
    qlt (551, 640) (1103, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (551, 640) (1103, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell005 :
    qlt (1103, 1280) (69, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1103, 1280) (69, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell006 :
    qlt (69, 80) (221, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (69, 80) (221, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell007 :
    qlt (221, 256) (553, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (221, 256) (553, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell008 :
    qlt (553, 640) (1107, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (553, 640) (1107, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_033_cell009 :
    qlt (1107, 1280) (277, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1107, 1280) (277, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_033 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_033_b = true := by
  simp only [q4F_vhi_033_b, cellsOK, root088_m3_q4F_vhi_033_cell000.1, root088_m3_q4F_vhi_033_cell000.2, root088_m3_q4F_vhi_033_cell001.1, root088_m3_q4F_vhi_033_cell001.2, root088_m3_q4F_vhi_033_cell002.1, root088_m3_q4F_vhi_033_cell002.2, root088_m3_q4F_vhi_033_cell003.1, root088_m3_q4F_vhi_033_cell003.2, root088_m3_q4F_vhi_033_cell004.1, root088_m3_q4F_vhi_033_cell004.2, root088_m3_q4F_vhi_033_cell005.1, root088_m3_q4F_vhi_033_cell005.2, root088_m3_q4F_vhi_033_cell006.1, root088_m3_q4F_vhi_033_cell006.2, root088_m3_q4F_vhi_033_cell007.1, root088_m3_q4F_vhi_033_cell007.2, root088_m3_q4F_vhi_033_cell008.1, root088_m3_q4F_vhi_033_cell008.2, root088_m3_q4F_vhi_033_cell009.1, root088_m3_q4F_vhi_033_cell009.2, Bool.true_and]

/-- Breakpoints of cells 340..349 of piece `vhi` (q = 4). -/
def q4F_vhi_034_b : List QF := [
  (277, 320), (1109, 1280), (111, 128), (1111, 1280),
  (139, 160), (1113, 1280), (557, 640), (223, 256),
  (279, 320), (1117, 1280), (559, 640)]

private theorem root088_m3_q4F_vhi_034_cell000 :
    qlt (277, 320) (1109, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (277, 320) (1109, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell001 :
    qlt (1109, 1280) (111, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1109, 1280) (111, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell002 :
    qlt (111, 128) (1111, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (111, 128) (1111, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell003 :
    qlt (1111, 1280) (139, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1111, 1280) (139, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell004 :
    qlt (139, 160) (1113, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (139, 160) (1113, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell005 :
    qlt (1113, 1280) (557, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1113, 1280) (557, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell006 :
    qlt (557, 640) (223, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (557, 640) (223, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell007 :
    qlt (223, 256) (279, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (223, 256) (279, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell008 :
    qlt (279, 320) (1117, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (279, 320) (1117, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_034_cell009 :
    qlt (1117, 1280) (559, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1117, 1280) (559, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_034 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_034_b = true := by
  simp only [q4F_vhi_034_b, cellsOK, root088_m3_q4F_vhi_034_cell000.1, root088_m3_q4F_vhi_034_cell000.2, root088_m3_q4F_vhi_034_cell001.1, root088_m3_q4F_vhi_034_cell001.2, root088_m3_q4F_vhi_034_cell002.1, root088_m3_q4F_vhi_034_cell002.2, root088_m3_q4F_vhi_034_cell003.1, root088_m3_q4F_vhi_034_cell003.2, root088_m3_q4F_vhi_034_cell004.1, root088_m3_q4F_vhi_034_cell004.2, root088_m3_q4F_vhi_034_cell005.1, root088_m3_q4F_vhi_034_cell005.2, root088_m3_q4F_vhi_034_cell006.1, root088_m3_q4F_vhi_034_cell006.2, root088_m3_q4F_vhi_034_cell007.1, root088_m3_q4F_vhi_034_cell007.2, root088_m3_q4F_vhi_034_cell008.1, root088_m3_q4F_vhi_034_cell008.2, root088_m3_q4F_vhi_034_cell009.1, root088_m3_q4F_vhi_034_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
