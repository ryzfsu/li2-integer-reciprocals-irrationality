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

/-- Breakpoints of cells 0..5 of piece `arc1` (q = 4). -/
def q4F_arc1_000_b : List QF := [
  (0, 1), (1, 8), (1, 4), (5, 16),
  (11, 32), (3, 8), (25, 64)]

private theorem root088_m3_q4F_arc1_000_cell000 :
    qlt (0, 1) (1, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (0, 1) (1, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_000_cell001 :
    qlt (1, 8) (1, 4) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (1, 8) (1, 4)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_000_cell002 :
    qlt (1, 4) (5, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (1, 4) (5, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_000_cell003 :
    qlt (5, 16) (11, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (5, 16) (11, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_000_cell004 :
    qlt (11, 32) (3, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (11, 32) (3, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_000_cell005 :
    qlt (3, 8) (25, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (3, 8) (25, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_000 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_000_b = true := by
  simp only [q4F_arc1_000_b, cellsOK, root088_m3_q4F_arc1_000_cell000.1, root088_m3_q4F_arc1_000_cell000.2, root088_m3_q4F_arc1_000_cell001.1, root088_m3_q4F_arc1_000_cell001.2, root088_m3_q4F_arc1_000_cell002.1, root088_m3_q4F_arc1_000_cell002.2, root088_m3_q4F_arc1_000_cell003.1, root088_m3_q4F_arc1_000_cell003.2, root088_m3_q4F_arc1_000_cell004.1, root088_m3_q4F_arc1_000_cell004.2, root088_m3_q4F_arc1_000_cell005.1, root088_m3_q4F_arc1_000_cell005.2, Bool.true_and]

/-- Breakpoints of cells 6..11 of piece `arc1` (q = 4). -/
def q4F_arc1_001_b : List QF := [
  (25, 64), (13, 32), (53, 128), (27, 64),
  (109, 256), (55, 128), (111, 256)]

private theorem root088_m3_q4F_arc1_001_cell000 :
    qlt (25, 64) (13, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (25, 64) (13, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_001_cell001 :
    qlt (13, 32) (53, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (13, 32) (53, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_001_cell002 :
    qlt (53, 128) (27, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (53, 128) (27, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_001_cell003 :
    qlt (27, 64) (109, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (27, 64) (109, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_001_cell004 :
    qlt (109, 256) (55, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (109, 256) (55, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_001_cell005 :
    qlt (55, 128) (111, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (55, 128) (111, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_001 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_001_b = true := by
  simp only [q4F_arc1_001_b, cellsOK, root088_m3_q4F_arc1_001_cell000.1, root088_m3_q4F_arc1_001_cell000.2, root088_m3_q4F_arc1_001_cell001.1, root088_m3_q4F_arc1_001_cell001.2, root088_m3_q4F_arc1_001_cell002.1, root088_m3_q4F_arc1_001_cell002.2, root088_m3_q4F_arc1_001_cell003.1, root088_m3_q4F_arc1_001_cell003.2, root088_m3_q4F_arc1_001_cell004.1, root088_m3_q4F_arc1_001_cell004.2, root088_m3_q4F_arc1_001_cell005.1, root088_m3_q4F_arc1_001_cell005.2, Bool.true_and]

/-- Breakpoints of cells 12..17 of piece `arc1` (q = 4). -/
def q4F_arc1_002_b : List QF := [
  (111, 256), (7, 16), (113, 256), (57, 128),
  (115, 256), (29, 64), (117, 256)]

private theorem root088_m3_q4F_arc1_002_cell000 :
    qlt (111, 256) (7, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (111, 256) (7, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_002_cell001 :
    qlt (7, 16) (113, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (7, 16) (113, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_002_cell002 :
    qlt (113, 256) (57, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (113, 256) (57, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_002_cell003 :
    qlt (57, 128) (115, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (57, 128) (115, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_002_cell004 :
    qlt (115, 256) (29, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (115, 256) (29, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_002_cell005 :
    qlt (29, 64) (117, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (29, 64) (117, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_002 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_002_b = true := by
  simp only [q4F_arc1_002_b, cellsOK, root088_m3_q4F_arc1_002_cell000.1, root088_m3_q4F_arc1_002_cell000.2, root088_m3_q4F_arc1_002_cell001.1, root088_m3_q4F_arc1_002_cell001.2, root088_m3_q4F_arc1_002_cell002.1, root088_m3_q4F_arc1_002_cell002.2, root088_m3_q4F_arc1_002_cell003.1, root088_m3_q4F_arc1_002_cell003.2, root088_m3_q4F_arc1_002_cell004.1, root088_m3_q4F_arc1_002_cell004.2, root088_m3_q4F_arc1_002_cell005.1, root088_m3_q4F_arc1_002_cell005.2, Bool.true_and]

/-- Breakpoints of cells 18..23 of piece `arc1` (q = 4). -/
def q4F_arc1_003_b : List QF := [
  (117, 256), (59, 128), (119, 256), (15, 32),
  (121, 256), (61, 128), (123, 256)]

private theorem root088_m3_q4F_arc1_003_cell000 :
    qlt (117, 256) (59, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (117, 256) (59, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_003_cell001 :
    qlt (59, 128) (119, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (59, 128) (119, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_003_cell002 :
    qlt (119, 256) (15, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (119, 256) (15, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_003_cell003 :
    qlt (15, 32) (121, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (15, 32) (121, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_003_cell004 :
    qlt (121, 256) (61, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (121, 256) (61, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_003_cell005 :
    qlt (61, 128) (123, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (61, 128) (123, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_003 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_003_b = true := by
  simp only [q4F_arc1_003_b, cellsOK, root088_m3_q4F_arc1_003_cell000.1, root088_m3_q4F_arc1_003_cell000.2, root088_m3_q4F_arc1_003_cell001.1, root088_m3_q4F_arc1_003_cell001.2, root088_m3_q4F_arc1_003_cell002.1, root088_m3_q4F_arc1_003_cell002.2, root088_m3_q4F_arc1_003_cell003.1, root088_m3_q4F_arc1_003_cell003.2, root088_m3_q4F_arc1_003_cell004.1, root088_m3_q4F_arc1_003_cell004.2, root088_m3_q4F_arc1_003_cell005.1, root088_m3_q4F_arc1_003_cell005.2, Bool.true_and]

/-- Breakpoints of cells 24..29 of piece `arc1` (q = 4). -/
def q4F_arc1_004_b : List QF := [
  (123, 256), (31, 64), (125, 256), (63, 128),
  (127, 256), (1, 2), (129, 256)]

private theorem root088_m3_q4F_arc1_004_cell000 :
    qlt (123, 256) (31, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (123, 256) (31, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_004_cell001 :
    qlt (31, 64) (125, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (31, 64) (125, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_004_cell002 :
    qlt (125, 256) (63, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (125, 256) (63, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_004_cell003 :
    qlt (63, 128) (127, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (63, 128) (127, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_004_cell004 :
    qlt (127, 256) (1, 2) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (127, 256) (1, 2)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_004_cell005 :
    qlt (1, 2) (129, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (1, 2) (129, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_004 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_004_b = true := by
  simp only [q4F_arc1_004_b, cellsOK, root088_m3_q4F_arc1_004_cell000.1, root088_m3_q4F_arc1_004_cell000.2, root088_m3_q4F_arc1_004_cell001.1, root088_m3_q4F_arc1_004_cell001.2, root088_m3_q4F_arc1_004_cell002.1, root088_m3_q4F_arc1_004_cell002.2, root088_m3_q4F_arc1_004_cell003.1, root088_m3_q4F_arc1_004_cell003.2, root088_m3_q4F_arc1_004_cell004.1, root088_m3_q4F_arc1_004_cell004.2, root088_m3_q4F_arc1_004_cell005.1, root088_m3_q4F_arc1_004_cell005.2, Bool.true_and]

/-- Breakpoints of cells 30..35 of piece `arc1` (q = 4). -/
def q4F_arc1_005_b : List QF := [
  (129, 256), (65, 128), (131, 256), (33, 64),
  (133, 256), (67, 128), (135, 256)]

private theorem root088_m3_q4F_arc1_005_cell000 :
    qlt (129, 256) (65, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (129, 256) (65, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_005_cell001 :
    qlt (65, 128) (131, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (65, 128) (131, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_005_cell002 :
    qlt (131, 256) (33, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (131, 256) (33, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_005_cell003 :
    qlt (33, 64) (133, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (33, 64) (133, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_005_cell004 :
    qlt (133, 256) (67, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (133, 256) (67, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_005_cell005 :
    qlt (67, 128) (135, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (67, 128) (135, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_005 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_005_b = true := by
  simp only [q4F_arc1_005_b, cellsOK, root088_m3_q4F_arc1_005_cell000.1, root088_m3_q4F_arc1_005_cell000.2, root088_m3_q4F_arc1_005_cell001.1, root088_m3_q4F_arc1_005_cell001.2, root088_m3_q4F_arc1_005_cell002.1, root088_m3_q4F_arc1_005_cell002.2, root088_m3_q4F_arc1_005_cell003.1, root088_m3_q4F_arc1_005_cell003.2, root088_m3_q4F_arc1_005_cell004.1, root088_m3_q4F_arc1_005_cell004.2, root088_m3_q4F_arc1_005_cell005.1, root088_m3_q4F_arc1_005_cell005.2, Bool.true_and]

/-- Breakpoints of cells 36..41 of piece `arc1` (q = 4). -/
def q4F_arc1_006_b : List QF := [
  (135, 256), (17, 32), (137, 256), (69, 128),
  (139, 256), (35, 64), (141, 256)]

private theorem root088_m3_q4F_arc1_006_cell000 :
    qlt (135, 256) (17, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (135, 256) (17, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_006_cell001 :
    qlt (17, 32) (137, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (17, 32) (137, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_006_cell002 :
    qlt (137, 256) (69, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (137, 256) (69, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_006_cell003 :
    qlt (69, 128) (139, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (69, 128) (139, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_006_cell004 :
    qlt (139, 256) (35, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (139, 256) (35, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_006_cell005 :
    qlt (35, 64) (141, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (35, 64) (141, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_006 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_006_b = true := by
  simp only [q4F_arc1_006_b, cellsOK, root088_m3_q4F_arc1_006_cell000.1, root088_m3_q4F_arc1_006_cell000.2, root088_m3_q4F_arc1_006_cell001.1, root088_m3_q4F_arc1_006_cell001.2, root088_m3_q4F_arc1_006_cell002.1, root088_m3_q4F_arc1_006_cell002.2, root088_m3_q4F_arc1_006_cell003.1, root088_m3_q4F_arc1_006_cell003.2, root088_m3_q4F_arc1_006_cell004.1, root088_m3_q4F_arc1_006_cell004.2, root088_m3_q4F_arc1_006_cell005.1, root088_m3_q4F_arc1_006_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
