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

public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R005
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R006

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 84..89 of piece `arc1` (q = 6). -/
def q6F_arc1_014_b : List QF := [
  (99, 128), (199, 256), (25, 32), (201, 256),
  (101, 128), (51, 64), (205, 256)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_014 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_014_b = true := by
  simpa only [q6F_arc1_014_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R000.receipt

/-- Breakpoints of cells 90..95 of piece `arc1` (q = 6). -/
def q6F_arc1_015_b : List QF := [
  (205, 256), (103, 128), (207, 256), (13, 16),
  (209, 256), (105, 128), (53, 64)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_015 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_015_b = true := by
  simpa only [q6F_arc1_015_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R001.receipt

/-- Breakpoints of cells 96..101 of piece `arc1` (q = 6). -/
def q6F_arc1_016_b : List QF := [
  (53, 64), (213, 256), (107, 128), (215, 256),
  (27, 32), (109, 128), (219, 256)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_016 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_016_b = true := by
  simpa only [q6F_arc1_016_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R002.receipt

/-- Breakpoints of cells 102..107 of piece `arc1` (q = 6). -/
def q6F_arc1_017_b : List QF := [
  (219, 256), (55, 64), (221, 256), (111, 128),
  (7, 8), (113, 128), (57, 64)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_017 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_017_b = true := by
  simpa only [q6F_arc1_017_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R003.receipt

/-- Breakpoints of cells 108..113 of piece `arc1` (q = 6). -/
def q6F_arc1_018_b : List QF := [
  (57, 64), (115, 128), (29, 32), (117, 128),
  (59, 64), (119, 128), (15, 16)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_018 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_018_b = true := by
  simpa only [q6F_arc1_018_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R004.receipt

/-- Breakpoints of cells 114..119 of piece `arc1` (q = 6). -/
def q6F_arc1_019_b : List QF := [
  (15, 16), (121, 128), (61, 64), (123, 128),
  (31, 32), (125, 128), (63, 64)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_019 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_019_b = true := by
  simpa only [q6F_arc1_019_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R005.receipt

/-- Breakpoints of cells 120..121 of piece `arc1` (q = 6). -/
def q6F_arc1_020_b : List QF := [
  (63, 64), (127, 128), (1, 1)]

/-- 2 cells, about 710 transcendental evaluations (field mode). -/
theorem q6F_arc1_020 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_020_b = true := by
  simpa only [q6F_arc1_020_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R006.receipt

end Li2Lean.V.EnergyCertI

end
