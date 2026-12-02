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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts

public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R005
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R006

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 280..289 of piece `vhi` (q = 6). -/
def q6F_vhi_028_b : List QF := [
  (131, 160), (1049, 1280), (105, 128), (1051, 1280),
  (263, 320), (1053, 1280), (527, 640), (211, 256),
  (33, 40), (1057, 1280), (529, 640)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_028 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_028_b = true := by
  simpa only [q6F_vhi_028_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R000.receipt

/-- Breakpoints of cells 290..299 of piece `vhi` (q = 6). -/
def q6F_vhi_029_b : List QF := [
  (529, 640), (1059, 1280), (53, 64), (1061, 1280),
  (531, 640), (1063, 1280), (133, 160), (213, 256),
  (533, 640), (1067, 1280), (267, 320)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_029 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_029_b = true := by
  simpa only [q6F_vhi_029_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R001.receipt

/-- Breakpoints of cells 300..309 of piece `vhi` (q = 6). -/
def q6F_vhi_030_b : List QF := [
  (267, 320), (1069, 1280), (107, 128), (1071, 1280),
  (67, 80), (1073, 1280), (537, 640), (215, 256),
  (269, 320), (1077, 1280), (539, 640)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_030 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_030_b = true := by
  simpa only [q6F_vhi_030_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R002.receipt

/-- Breakpoints of cells 310..319 of piece `vhi` (q = 6). -/
def q6F_vhi_031_b : List QF := [
  (539, 640), (1079, 1280), (27, 32), (1081, 1280),
  (541, 640), (1083, 1280), (271, 320), (217, 256),
  (543, 640), (1087, 1280), (17, 20)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_031 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_031_b = true := by
  simpa only [q6F_vhi_031_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R003.receipt

/-- Breakpoints of cells 320..329 of piece `vhi` (q = 6). -/
def q6F_vhi_032_b : List QF := [
  (17, 20), (1089, 1280), (109, 128), (1091, 1280),
  (273, 320), (1093, 1280), (547, 640), (219, 256),
  (137, 160), (1097, 1280), (549, 640)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_032 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_032_b = true := by
  simpa only [q6F_vhi_032_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R004.receipt

/-- Breakpoints of cells 330..339 of piece `vhi` (q = 6). -/
def q6F_vhi_033_b : List QF := [
  (549, 640), (1099, 1280), (55, 64), (1101, 1280),
  (551, 640), (1103, 1280), (69, 80), (221, 256),
  (553, 640), (1107, 1280), (277, 320)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_033 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_033_b = true := by
  simpa only [q6F_vhi_033_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R005.receipt

/-- Breakpoints of cells 340..349 of piece `vhi` (q = 6). -/
def q6F_vhi_034_b : List QF := [
  (277, 320), (1109, 1280), (111, 128), (1111, 1280),
  (139, 160), (1113, 1280), (557, 640), (223, 256),
  (279, 320), (1117, 1280), (559, 640)]

/-- 10 cells, about 2230 transcendental evaluations (field mode). -/
theorem q6F_vhi_034 :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) q6F_vhi_034_b = true := by
  simpa only [q6F_vhi_034_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi04R006.receipt

end Li2Lean.V.EnergyCertI

end
