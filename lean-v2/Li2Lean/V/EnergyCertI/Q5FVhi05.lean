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

public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R005
public import Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R006

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 350..359 of piece `vhi` (q = 5). -/
def q5F_vhi_035_b : List QF := [
  (559, 640), (1119, 1280), (7, 8), (1121, 1280),
  (561, 640), (1123, 1280), (281, 320), (225, 256),
  (563, 640), (1127, 1280), (141, 160)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_035 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_035_b = true := by
  simpa only [q5F_vhi_035_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R000.receipt

/-- Breakpoints of cells 360..369 of piece `vhi` (q = 5). -/
def q5F_vhi_036_b : List QF := [
  (141, 160), (1129, 1280), (113, 128), (1131, 1280),
  (283, 320), (1133, 1280), (567, 640), (227, 256),
  (71, 80), (1137, 1280), (569, 640)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_036 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_036_b = true := by
  simpa only [q5F_vhi_036_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R001.receipt

/-- Breakpoints of cells 370..379 of piece `vhi` (q = 5). -/
def q5F_vhi_037_b : List QF := [
  (569, 640), (1139, 1280), (57, 64), (1141, 1280),
  (571, 640), (1143, 1280), (143, 160), (229, 256),
  (573, 640), (1147, 1280), (287, 320)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_037 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_037_b = true := by
  simpa only [q5F_vhi_037_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R002.receipt

/-- Breakpoints of cells 380..389 of piece `vhi` (q = 5). -/
def q5F_vhi_038_b : List QF := [
  (287, 320), (1149, 1280), (115, 128), (1151, 1280),
  (9, 10), (1153, 1280), (577, 640), (231, 256),
  (289, 320), (1157, 1280), (579, 640)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_038 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_038_b = true := by
  simpa only [q5F_vhi_038_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R003.receipt

/-- Breakpoints of cells 390..399 of piece `vhi` (q = 5). -/
def q5F_vhi_039_b : List QF := [
  (579, 640), (1159, 1280), (29, 32), (1161, 1280),
  (581, 640), (1163, 1280), (291, 320), (233, 256),
  (2331, 2560), (583, 640), (2333, 2560)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_039 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_039_b = true := by
  simpa only [q5F_vhi_039_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R004.receipt

/-- Breakpoints of cells 400..409 of piece `vhi` (q = 5). -/
def q5F_vhi_040_b : List QF := [
  (2333, 2560), (1167, 1280), (467, 512), (73, 80),
  (2337, 2560), (1169, 1280), (2339, 2560), (117, 128),
  (2341, 2560), (1171, 1280), (2343, 2560)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_040 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_040_b = true := by
  simpa only [q5F_vhi_040_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R005.receipt

/-- Breakpoints of cells 410..419 of piece `vhi` (q = 5). -/
def q5F_vhi_041_b : List QF := [
  (2343, 2560), (293, 320), (1173, 1280), (587, 640),
  (235, 256), (147, 160), (1177, 1280), (589, 640),
  (1179, 1280), (59, 64), (2361, 2560)]

/-- 10 cells, about 2240 transcendental evaluations (field mode). -/
theorem q5F_vhi_041 :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) q5F_vhi_041_b = true := by
  simpa only [q5F_vhi_041_b] using Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R006.receipt

end Li2Lean.V.EnergyCertI

end
