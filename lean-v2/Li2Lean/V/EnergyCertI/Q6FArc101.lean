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

public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R005
public import Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R006

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 42..47 of piece `arc1` (q = 6). -/
def q6F_arc1_007_b : List QF := [
  (39, 64), (157, 256), (79, 128), (159, 256),
  (5, 8), (161, 256), (81, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_007 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_007_b = true := by
  simpa only [q6F_arc1_007_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R000.receipt

/-- Breakpoints of cells 48..53 of piece `arc1` (q = 6). -/
def q6F_arc1_008_b : List QF := [
  (81, 128), (163, 256), (41, 64), (165, 256),
  (83, 128), (167, 256), (21, 32)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_008 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_008_b = true := by
  simpa only [q6F_arc1_008_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R001.receipt

/-- Breakpoints of cells 54..59 of piece `arc1` (q = 6). -/
def q6F_arc1_009_b : List QF := [
  (21, 32), (169, 256), (85, 128), (171, 256),
  (43, 64), (173, 256), (87, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_009 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_009_b = true := by
  simpa only [q6F_arc1_009_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R002.receipt

/-- Breakpoints of cells 60..65 of piece `arc1` (q = 6). -/
def q6F_arc1_010_b : List QF := [
  (87, 128), (175, 256), (11, 16), (177, 256),
  (89, 128), (179, 256), (45, 64)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_010 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_010_b = true := by
  simpa only [q6F_arc1_010_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R003.receipt

/-- Breakpoints of cells 66..71 of piece `arc1` (q = 6). -/
def q6F_arc1_011_b : List QF := [
  (45, 64), (181, 256), (91, 128), (183, 256),
  (23, 32), (185, 256), (93, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_011 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_011_b = true := by
  simpa only [q6F_arc1_011_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R004.receipt

/-- Breakpoints of cells 72..77 of piece `arc1` (q = 6). -/
def q6F_arc1_012_b : List QF := [
  (93, 128), (187, 256), (47, 64), (189, 256),
  (95, 128), (191, 256), (3, 4)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_012 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_012_b = true := by
  simpa only [q6F_arc1_012_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R005.receipt

/-- Breakpoints of cells 78..83 of piece `arc1` (q = 6). -/
def q6F_arc1_013_b : List QF := [
  (3, 4), (193, 256), (97, 128), (195, 256),
  (49, 64), (197, 256), (99, 128)]

/-- 6 cells, about 2130 transcendental evaluations (field mode). -/
theorem q6F_arc1_013 :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) q6F_arc1_013_b = true := by
  simpa only [q6F_arc1_013_b] using Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R006.receipt

end Li2Lean.V.EnergyCertI

end
