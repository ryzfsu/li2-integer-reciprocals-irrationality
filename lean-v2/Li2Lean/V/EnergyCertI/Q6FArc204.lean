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

public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R005
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R006

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 168..173 of piece `arc2` (q = 6). -/
def q6F_arc2_028_b : List QF := [
  (21, 32), (169, 256), (85, 128), (171, 256),
  (43, 64), (173, 256), (87, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_028 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_028_b = true := by
  simpa only [q6F_arc2_028_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R000.receipt

/-- Breakpoints of cells 174..179 of piece `arc2` (q = 6). -/
def q6F_arc2_029_b : List QF := [
  (87, 128), (175, 256), (11, 16), (177, 256),
  (89, 128), (179, 256), (45, 64)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_029 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_029_b = true := by
  simpa only [q6F_arc2_029_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R001.receipt

/-- Breakpoints of cells 180..185 of piece `arc2` (q = 6). -/
def q6F_arc2_030_b : List QF := [
  (45, 64), (181, 256), (91, 128), (183, 256),
  (23, 32), (185, 256), (93, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_030 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_030_b = true := by
  simpa only [q6F_arc2_030_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R002.receipt

/-- Breakpoints of cells 186..191 of piece `arc2` (q = 6). -/
def q6F_arc2_031_b : List QF := [
  (93, 128), (187, 256), (47, 64), (189, 256),
  (95, 128), (191, 256), (3, 4)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_031 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_031_b = true := by
  simpa only [q6F_arc2_031_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R003.receipt

/-- Breakpoints of cells 192..197 of piece `arc2` (q = 6). -/
def q6F_arc2_032_b : List QF := [
  (3, 4), (193, 256), (97, 128), (195, 256),
  (49, 64), (197, 256), (99, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_032 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_032_b = true := by
  simpa only [q6F_arc2_032_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R004.receipt

/-- Breakpoints of cells 198..203 of piece `arc2` (q = 6). -/
def q6F_arc2_033_b : List QF := [
  (99, 128), (199, 256), (25, 32), (201, 256),
  (101, 128), (51, 64), (205, 256)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_033 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_033_b = true := by
  simpa only [q6F_arc2_033_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R005.receipt

/-- Breakpoints of cells 204..209 of piece `arc2` (q = 6). -/
def q6F_arc2_034_b : List QF := [
  (205, 256), (103, 128), (207, 256), (13, 16),
  (105, 128), (53, 64), (213, 256)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc2_034 :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) q6F_arc2_034_b = true := by
  simpa only [q6F_arc2_034_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R006.receipt

end Li2Lean.V.EnergyCertI

end
