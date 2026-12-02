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

/-- Breakpoints of cells 0..5 of piece `arc2` (q = 4). -/
def q4F_arc2_000_b : List QF := [
  (0, 1), (1, 256), (1, 128), (3, 256),
  (1, 64), (5, 256), (3, 128)]

private theorem root088_m3_q4F_arc2_000_cell000 :
    qlt (0, 1) (1, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (0, 1) (1, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_000_cell001 :
    qlt (1, 256) (1, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 256) (1, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_000_cell002 :
    qlt (1, 128) (3, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 128) (3, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_000_cell003 :
    qlt (3, 256) (1, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (3, 256) (1, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_000_cell004 :
    qlt (1, 64) (5, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 64) (5, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_000_cell005 :
    qlt (5, 256) (3, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (5, 256) (3, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_000 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_000_b = true := by
  simp only [q4F_arc2_000_b, cellsOK, root088_m3_q4F_arc2_000_cell000.1, root088_m3_q4F_arc2_000_cell000.2, root088_m3_q4F_arc2_000_cell001.1, root088_m3_q4F_arc2_000_cell001.2, root088_m3_q4F_arc2_000_cell002.1, root088_m3_q4F_arc2_000_cell002.2, root088_m3_q4F_arc2_000_cell003.1, root088_m3_q4F_arc2_000_cell003.2, root088_m3_q4F_arc2_000_cell004.1, root088_m3_q4F_arc2_000_cell004.2, root088_m3_q4F_arc2_000_cell005.1, root088_m3_q4F_arc2_000_cell005.2, Bool.true_and]

/-- Breakpoints of cells 6..11 of piece `arc2` (q = 4). -/
def q4F_arc2_001_b : List QF := [
  (3, 128), (7, 256), (1, 32), (9, 256),
  (5, 128), (11, 256), (3, 64)]

private theorem root088_m3_q4F_arc2_001_cell000 :
    qlt (3, 128) (7, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (3, 128) (7, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_001_cell001 :
    qlt (7, 256) (1, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (7, 256) (1, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_001_cell002 :
    qlt (1, 32) (9, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 32) (9, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_001_cell003 :
    qlt (9, 256) (5, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (9, 256) (5, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_001_cell004 :
    qlt (5, 128) (11, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (5, 128) (11, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_001_cell005 :
    qlt (11, 256) (3, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (11, 256) (3, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_001 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_001_b = true := by
  simp only [q4F_arc2_001_b, cellsOK, root088_m3_q4F_arc2_001_cell000.1, root088_m3_q4F_arc2_001_cell000.2, root088_m3_q4F_arc2_001_cell001.1, root088_m3_q4F_arc2_001_cell001.2, root088_m3_q4F_arc2_001_cell002.1, root088_m3_q4F_arc2_001_cell002.2, root088_m3_q4F_arc2_001_cell003.1, root088_m3_q4F_arc2_001_cell003.2, root088_m3_q4F_arc2_001_cell004.1, root088_m3_q4F_arc2_001_cell004.2, root088_m3_q4F_arc2_001_cell005.1, root088_m3_q4F_arc2_001_cell005.2, Bool.true_and]

/-- Breakpoints of cells 12..17 of piece `arc2` (q = 4). -/
def q4F_arc2_002_b : List QF := [
  (3, 64), (13, 256), (7, 128), (15, 256),
  (1, 16), (17, 256), (9, 128)]

private theorem root088_m3_q4F_arc2_002_cell000 :
    qlt (3, 64) (13, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (3, 64) (13, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_002_cell001 :
    qlt (13, 256) (7, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (13, 256) (7, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_002_cell002 :
    qlt (7, 128) (15, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (7, 128) (15, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_002_cell003 :
    qlt (15, 256) (1, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (15, 256) (1, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_002_cell004 :
    qlt (1, 16) (17, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 16) (17, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_002_cell005 :
    qlt (17, 256) (9, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (17, 256) (9, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_002 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_002_b = true := by
  simp only [q4F_arc2_002_b, cellsOK, root088_m3_q4F_arc2_002_cell000.1, root088_m3_q4F_arc2_002_cell000.2, root088_m3_q4F_arc2_002_cell001.1, root088_m3_q4F_arc2_002_cell001.2, root088_m3_q4F_arc2_002_cell002.1, root088_m3_q4F_arc2_002_cell002.2, root088_m3_q4F_arc2_002_cell003.1, root088_m3_q4F_arc2_002_cell003.2, root088_m3_q4F_arc2_002_cell004.1, root088_m3_q4F_arc2_002_cell004.2, root088_m3_q4F_arc2_002_cell005.1, root088_m3_q4F_arc2_002_cell005.2, Bool.true_and]

/-- Breakpoints of cells 18..23 of piece `arc2` (q = 4). -/
def q4F_arc2_003_b : List QF := [
  (9, 128), (19, 256), (5, 64), (21, 256),
  (11, 128), (23, 256), (3, 32)]

private theorem root088_m3_q4F_arc2_003_cell000 :
    qlt (9, 128) (19, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (9, 128) (19, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_003_cell001 :
    qlt (19, 256) (5, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (19, 256) (5, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_003_cell002 :
    qlt (5, 64) (21, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (5, 64) (21, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_003_cell003 :
    qlt (21, 256) (11, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (21, 256) (11, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_003_cell004 :
    qlt (11, 128) (23, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (11, 128) (23, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_003_cell005 :
    qlt (23, 256) (3, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (23, 256) (3, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_003 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_003_b = true := by
  simp only [q4F_arc2_003_b, cellsOK, root088_m3_q4F_arc2_003_cell000.1, root088_m3_q4F_arc2_003_cell000.2, root088_m3_q4F_arc2_003_cell001.1, root088_m3_q4F_arc2_003_cell001.2, root088_m3_q4F_arc2_003_cell002.1, root088_m3_q4F_arc2_003_cell002.2, root088_m3_q4F_arc2_003_cell003.1, root088_m3_q4F_arc2_003_cell003.2, root088_m3_q4F_arc2_003_cell004.1, root088_m3_q4F_arc2_003_cell004.2, root088_m3_q4F_arc2_003_cell005.1, root088_m3_q4F_arc2_003_cell005.2, Bool.true_and]

/-- Breakpoints of cells 24..29 of piece `arc2` (q = 4). -/
def q4F_arc2_004_b : List QF := [
  (3, 32), (25, 256), (13, 128), (27, 256),
  (7, 64), (29, 256), (15, 128)]

private theorem root088_m3_q4F_arc2_004_cell000 :
    qlt (3, 32) (25, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (3, 32) (25, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_004_cell001 :
    qlt (25, 256) (13, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (25, 256) (13, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_004_cell002 :
    qlt (13, 128) (27, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (13, 128) (27, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_004_cell003 :
    qlt (27, 256) (7, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (27, 256) (7, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_004_cell004 :
    qlt (7, 64) (29, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (7, 64) (29, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_004_cell005 :
    qlt (29, 256) (15, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (29, 256) (15, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_004 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_004_b = true := by
  simp only [q4F_arc2_004_b, cellsOK, root088_m3_q4F_arc2_004_cell000.1, root088_m3_q4F_arc2_004_cell000.2, root088_m3_q4F_arc2_004_cell001.1, root088_m3_q4F_arc2_004_cell001.2, root088_m3_q4F_arc2_004_cell002.1, root088_m3_q4F_arc2_004_cell002.2, root088_m3_q4F_arc2_004_cell003.1, root088_m3_q4F_arc2_004_cell003.2, root088_m3_q4F_arc2_004_cell004.1, root088_m3_q4F_arc2_004_cell004.2, root088_m3_q4F_arc2_004_cell005.1, root088_m3_q4F_arc2_004_cell005.2, Bool.true_and]

/-- Breakpoints of cells 30..35 of piece `arc2` (q = 4). -/
def q4F_arc2_005_b : List QF := [
  (15, 128), (31, 256), (1, 8), (33, 256),
  (17, 128), (35, 256), (9, 64)]

private theorem root088_m3_q4F_arc2_005_cell000 :
    qlt (15, 128) (31, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (15, 128) (31, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_005_cell001 :
    qlt (31, 256) (1, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (31, 256) (1, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_005_cell002 :
    qlt (1, 8) (33, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 8) (33, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_005_cell003 :
    qlt (33, 256) (17, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (33, 256) (17, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_005_cell004 :
    qlt (17, 128) (35, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (17, 128) (35, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_005_cell005 :
    qlt (35, 256) (9, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (35, 256) (9, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_005 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_005_b = true := by
  simp only [q4F_arc2_005_b, cellsOK, root088_m3_q4F_arc2_005_cell000.1, root088_m3_q4F_arc2_005_cell000.2, root088_m3_q4F_arc2_005_cell001.1, root088_m3_q4F_arc2_005_cell001.2, root088_m3_q4F_arc2_005_cell002.1, root088_m3_q4F_arc2_005_cell002.2, root088_m3_q4F_arc2_005_cell003.1, root088_m3_q4F_arc2_005_cell003.2, root088_m3_q4F_arc2_005_cell004.1, root088_m3_q4F_arc2_005_cell004.2, root088_m3_q4F_arc2_005_cell005.1, root088_m3_q4F_arc2_005_cell005.2, Bool.true_and]

/-- Breakpoints of cells 36..41 of piece `arc2` (q = 4). -/
def q4F_arc2_006_b : List QF := [
  (9, 64), (37, 256), (19, 128), (39, 256),
  (5, 32), (41, 256), (21, 128)]

private theorem root088_m3_q4F_arc2_006_cell000 :
    qlt (9, 64) (37, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (9, 64) (37, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_006_cell001 :
    qlt (37, 256) (19, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (37, 256) (19, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_006_cell002 :
    qlt (19, 128) (39, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (19, 128) (39, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_006_cell003 :
    qlt (39, 256) (5, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (39, 256) (5, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_006_cell004 :
    qlt (5, 32) (41, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (5, 32) (41, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_006_cell005 :
    qlt (41, 256) (21, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (41, 256) (21, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_006 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_006_b = true := by
  simp only [q4F_arc2_006_b, cellsOK, root088_m3_q4F_arc2_006_cell000.1, root088_m3_q4F_arc2_006_cell000.2, root088_m3_q4F_arc2_006_cell001.1, root088_m3_q4F_arc2_006_cell001.2, root088_m3_q4F_arc2_006_cell002.1, root088_m3_q4F_arc2_006_cell002.2, root088_m3_q4F_arc2_006_cell003.1, root088_m3_q4F_arc2_006_cell003.2, root088_m3_q4F_arc2_006_cell004.1, root088_m3_q4F_arc2_006_cell004.2, root088_m3_q4F_arc2_006_cell005.1, root088_m3_q4F_arc2_006_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
