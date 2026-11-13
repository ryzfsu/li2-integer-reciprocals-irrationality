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

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 210..215 of piece `arc2` (q = 4). -/
def q4F_arc2_035_b : List QF := [
  (105, 128), (211, 256), (53, 64), (213, 256),
  (107, 128), (215, 256), (27, 32)]

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_035 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_035_b = true := by
  decide +kernel

/-- Breakpoints of cells 216..221 of piece `arc2` (q = 4). -/
def q4F_arc2_036_b : List QF := [
  (27, 32), (109, 128), (219, 256), (55, 64),
  (221, 256), (111, 128), (223, 256)]

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_036 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_036_b = true := by
  decide +kernel

/-- Breakpoints of cells 222..227 of piece `arc2` (q = 4). -/
def q4F_arc2_037_b : List QF := [
  (223, 256), (7, 8), (113, 128), (227, 256),
  (57, 64), (229, 256), (115, 128)]

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_037 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_037_b = true := by
  decide +kernel

/-- Breakpoints of cells 228..233 of piece `arc2` (q = 4). -/
def q4F_arc2_038_b : List QF := [
  (115, 128), (29, 32), (117, 128), (235, 256),
  (59, 64), (237, 256), (119, 128)]

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_038 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_038_b = true := by
  decide +kernel

/-- Breakpoints of cells 234..239 of piece `arc2` (q = 4). -/
def q4F_arc2_039_b : List QF := [
  (119, 128), (15, 16), (121, 128), (61, 64),
  (123, 128), (31, 32), (125, 128)]

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_039 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_039_b = true := by
  decide +kernel

/-- Breakpoints of cells 240..242 of piece `arc2` (q = 4). -/
def q4F_arc2_040_b : List QF := [
  (125, 128), (63, 64), (127, 128), (1, 1)]

/-- 3 cells, about 1095 transcendental evaluations (field mode). -/
theorem q4F_arc2_040 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_040_b = true := by
  decide +kernel

end Li2Lean.V.EnergyCertI

end
