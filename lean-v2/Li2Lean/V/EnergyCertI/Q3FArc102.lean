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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts

public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R005
public import Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R006

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 84..89 of piece `arc1` (q = 3). -/
def q3F_arc1_014_b : List QF := [
  (43, 64), (173, 256), (87, 128), (175, 256),
  (11, 16), (177, 256), (89, 128)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_014 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_014_b = true := by
  simpa only [q3F_arc1_014_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R000.receipt

/-- Breakpoints of cells 90..95 of piece `arc1` (q = 3). -/
def q3F_arc1_015_b : List QF := [
  (89, 128), (179, 256), (45, 64), (181, 256),
  (91, 128), (183, 256), (23, 32)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_015 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_015_b = true := by
  simpa only [q3F_arc1_015_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R001.receipt

/-- Breakpoints of cells 96..101 of piece `arc1` (q = 3). -/
def q3F_arc1_016_b : List QF := [
  (23, 32), (185, 256), (93, 128), (187, 256),
  (47, 64), (189, 256), (95, 128)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_016 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_016_b = true := by
  simpa only [q3F_arc1_016_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R002.receipt

/-- Breakpoints of cells 102..107 of piece `arc1` (q = 3). -/
def q3F_arc1_017_b : List QF := [
  (95, 128), (191, 256), (3, 4), (193, 256),
  (97, 128), (195, 256), (49, 64)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_017 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_017_b = true := by
  simpa only [q3F_arc1_017_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R003.receipt

/-- Breakpoints of cells 108..113 of piece `arc1` (q = 3). -/
def q3F_arc1_018_b : List QF := [
  (49, 64), (197, 256), (99, 128), (199, 256),
  (25, 32), (201, 256), (101, 128)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_018 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_018_b = true := by
  simpa only [q3F_arc1_018_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R004.receipt

/-- Breakpoints of cells 114..119 of piece `arc1` (q = 3). -/
def q3F_arc1_019_b : List QF := [
  (101, 128), (203, 256), (51, 64), (205, 256),
  (103, 128), (207, 256), (13, 16)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_019 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_019_b = true := by
  simpa only [q3F_arc1_019_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R005.receipt

/-- Breakpoints of cells 120..125 of piece `arc1` (q = 3). -/
def q3F_arc1_020_b : List QF := [
  (13, 16), (209, 256), (105, 128), (211, 256),
  (53, 64), (213, 256), (107, 128)]

/-- 6 cells, about 2202 transcendental evaluations (field mode). -/
theorem q3F_arc1_020 :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) q3F_arc1_020_b = true := by
  simpa only [q3F_arc1_020_b] using Li2Lean.V.EnergyCertI.Root114Split.Q3FArc102R006.receipt

end Li2Lean.V.EnergyCertI

end
