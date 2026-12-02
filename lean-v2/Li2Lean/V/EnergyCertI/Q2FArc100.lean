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

public import Li2Lean.V.EnergyCertI.Q2Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 0..5 of piece `arc1` (q = 2). -/
def q2F_arc1_000_b : List QF := [
  (0, 1), (1, 8), (3, 16), (1, 4),
  (9, 32), (19, 64), (5, 16)]

private theorem root088_m3_q2F_arc1_000_cell000 :
    qlt (0, 1) (1, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (0, 1) (1, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_000_cell001 :
    qlt (1, 8) (3, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (1, 8) (3, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_000_cell002 :
    qlt (3, 16) (1, 4) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (3, 16) (1, 4)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_000_cell003 :
    qlt (1, 4) (9, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (1, 4) (9, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_000_cell004 :
    qlt (9, 32) (19, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (9, 32) (19, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_000_cell005 :
    qlt (19, 64) (5, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (19, 64) (5, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_000 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_000_b = true := by
  simp only [q2F_arc1_000_b, cellsOK, root088_m3_q2F_arc1_000_cell000.1, root088_m3_q2F_arc1_000_cell000.2, root088_m3_q2F_arc1_000_cell001.1, root088_m3_q2F_arc1_000_cell001.2, root088_m3_q2F_arc1_000_cell002.1, root088_m3_q2F_arc1_000_cell002.2, root088_m3_q2F_arc1_000_cell003.1, root088_m3_q2F_arc1_000_cell003.2, root088_m3_q2F_arc1_000_cell004.1, root088_m3_q2F_arc1_000_cell004.2, root088_m3_q2F_arc1_000_cell005.1, root088_m3_q2F_arc1_000_cell005.2, Bool.true_and]

/-- Breakpoints of cells 6..11 of piece `arc1` (q = 2). -/
def q2F_arc1_001_b : List QF := [
  (5, 16), (41, 128), (21, 64), (43, 128),
  (11, 32), (89, 256), (45, 128)]

private theorem root088_m3_q2F_arc1_001_cell000 :
    qlt (5, 16) (41, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (5, 16) (41, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_001_cell001 :
    qlt (41, 128) (21, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (41, 128) (21, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_001_cell002 :
    qlt (21, 64) (43, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (21, 64) (43, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_001_cell003 :
    qlt (43, 128) (11, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (43, 128) (11, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_001_cell004 :
    qlt (11, 32) (89, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (11, 32) (89, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_001_cell005 :
    qlt (89, 256) (45, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (89, 256) (45, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_001 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_001_b = true := by
  simp only [q2F_arc1_001_b, cellsOK, root088_m3_q2F_arc1_001_cell000.1, root088_m3_q2F_arc1_001_cell000.2, root088_m3_q2F_arc1_001_cell001.1, root088_m3_q2F_arc1_001_cell001.2, root088_m3_q2F_arc1_001_cell002.1, root088_m3_q2F_arc1_001_cell002.2, root088_m3_q2F_arc1_001_cell003.1, root088_m3_q2F_arc1_001_cell003.2, root088_m3_q2F_arc1_001_cell004.1, root088_m3_q2F_arc1_001_cell004.2, root088_m3_q2F_arc1_001_cell005.1, root088_m3_q2F_arc1_001_cell005.2, Bool.true_and]

/-- Breakpoints of cells 12..17 of piece `arc1` (q = 2). -/
def q2F_arc1_002_b : List QF := [
  (45, 128), (91, 256), (23, 64), (93, 256),
  (187, 512), (47, 128), (189, 512)]

private theorem root088_m3_q2F_arc1_002_cell000 :
    qlt (45, 128) (91, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (45, 128) (91, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_002_cell001 :
    qlt (91, 256) (23, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (91, 256) (23, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_002_cell002 :
    qlt (23, 64) (93, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (23, 64) (93, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_002_cell003 :
    qlt (93, 256) (187, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (93, 256) (187, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_002_cell004 :
    qlt (187, 512) (47, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (187, 512) (47, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_002_cell005 :
    qlt (47, 128) (189, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (47, 128) (189, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_002 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_002_b = true := by
  simp only [q2F_arc1_002_b, cellsOK, root088_m3_q2F_arc1_002_cell000.1, root088_m3_q2F_arc1_002_cell000.2, root088_m3_q2F_arc1_002_cell001.1, root088_m3_q2F_arc1_002_cell001.2, root088_m3_q2F_arc1_002_cell002.1, root088_m3_q2F_arc1_002_cell002.2, root088_m3_q2F_arc1_002_cell003.1, root088_m3_q2F_arc1_002_cell003.2, root088_m3_q2F_arc1_002_cell004.1, root088_m3_q2F_arc1_002_cell004.2, root088_m3_q2F_arc1_002_cell005.1, root088_m3_q2F_arc1_002_cell005.2, Bool.true_and]

/-- Breakpoints of cells 18..23 of piece `arc1` (q = 2). -/
def q2F_arc1_003_b : List QF := [
  (189, 512), (95, 256), (191, 512), (3, 8),
  (193, 512), (97, 256), (195, 512)]

private theorem root088_m3_q2F_arc1_003_cell000 :
    qlt (189, 512) (95, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (189, 512) (95, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_003_cell001 :
    qlt (95, 256) (191, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (95, 256) (191, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_003_cell002 :
    qlt (191, 512) (3, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (191, 512) (3, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_003_cell003 :
    qlt (3, 8) (193, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (3, 8) (193, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_003_cell004 :
    qlt (193, 512) (97, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (193, 512) (97, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_003_cell005 :
    qlt (97, 256) (195, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (97, 256) (195, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_003 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_003_b = true := by
  simp only [q2F_arc1_003_b, cellsOK, root088_m3_q2F_arc1_003_cell000.1, root088_m3_q2F_arc1_003_cell000.2, root088_m3_q2F_arc1_003_cell001.1, root088_m3_q2F_arc1_003_cell001.2, root088_m3_q2F_arc1_003_cell002.1, root088_m3_q2F_arc1_003_cell002.2, root088_m3_q2F_arc1_003_cell003.1, root088_m3_q2F_arc1_003_cell003.2, root088_m3_q2F_arc1_003_cell004.1, root088_m3_q2F_arc1_003_cell004.2, root088_m3_q2F_arc1_003_cell005.1, root088_m3_q2F_arc1_003_cell005.2, Bool.true_and]

/-- Breakpoints of cells 24..29 of piece `arc1` (q = 2). -/
def q2F_arc1_004_b : List QF := [
  (195, 512), (49, 128), (197, 512), (99, 256),
  (199, 512), (25, 64), (101, 256)]

private theorem root088_m3_q2F_arc1_004_cell000 :
    qlt (195, 512) (49, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (195, 512) (49, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_004_cell001 :
    qlt (49, 128) (197, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (49, 128) (197, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_004_cell002 :
    qlt (197, 512) (99, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (197, 512) (99, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_004_cell003 :
    qlt (99, 256) (199, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (99, 256) (199, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_004_cell004 :
    qlt (199, 512) (25, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (199, 512) (25, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_004_cell005 :
    qlt (25, 64) (101, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (25, 64) (101, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_004 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_004_b = true := by
  simp only [q2F_arc1_004_b, cellsOK, root088_m3_q2F_arc1_004_cell000.1, root088_m3_q2F_arc1_004_cell000.2, root088_m3_q2F_arc1_004_cell001.1, root088_m3_q2F_arc1_004_cell001.2, root088_m3_q2F_arc1_004_cell002.1, root088_m3_q2F_arc1_004_cell002.2, root088_m3_q2F_arc1_004_cell003.1, root088_m3_q2F_arc1_004_cell003.2, root088_m3_q2F_arc1_004_cell004.1, root088_m3_q2F_arc1_004_cell004.2, root088_m3_q2F_arc1_004_cell005.1, root088_m3_q2F_arc1_004_cell005.2, Bool.true_and]

/-- Breakpoints of cells 30..35 of piece `arc1` (q = 2). -/
def q2F_arc1_005_b : List QF := [
  (101, 256), (51, 128), (103, 256), (13, 32),
  (105, 256), (53, 128), (107, 256)]

private theorem root088_m3_q2F_arc1_005_cell000 :
    qlt (101, 256) (51, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (101, 256) (51, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_005_cell001 :
    qlt (51, 128) (103, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (51, 128) (103, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_005_cell002 :
    qlt (103, 256) (13, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (103, 256) (13, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_005_cell003 :
    qlt (13, 32) (105, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (13, 32) (105, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_005_cell004 :
    qlt (105, 256) (53, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (105, 256) (53, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_005_cell005 :
    qlt (53, 128) (107, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (53, 128) (107, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_005 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_005_b = true := by
  simp only [q2F_arc1_005_b, cellsOK, root088_m3_q2F_arc1_005_cell000.1, root088_m3_q2F_arc1_005_cell000.2, root088_m3_q2F_arc1_005_cell001.1, root088_m3_q2F_arc1_005_cell001.2, root088_m3_q2F_arc1_005_cell002.1, root088_m3_q2F_arc1_005_cell002.2, root088_m3_q2F_arc1_005_cell003.1, root088_m3_q2F_arc1_005_cell003.2, root088_m3_q2F_arc1_005_cell004.1, root088_m3_q2F_arc1_005_cell004.2, root088_m3_q2F_arc1_005_cell005.1, root088_m3_q2F_arc1_005_cell005.2, Bool.true_and]

/-- Breakpoints of cells 36..41 of piece `arc1` (q = 2). -/
def q2F_arc1_006_b : List QF := [
  (107, 256), (27, 64), (109, 256), (55, 128),
  (111, 256), (7, 16), (113, 256)]

private theorem root088_m3_q2F_arc1_006_cell000 :
    qlt (107, 256) (27, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (107, 256) (27, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_006_cell001 :
    qlt (27, 64) (109, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (27, 64) (109, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_006_cell002 :
    qlt (109, 256) (55, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (109, 256) (55, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_006_cell003 :
    qlt (55, 128) (111, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (55, 128) (111, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_006_cell004 :
    qlt (111, 256) (7, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (111, 256) (7, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_006_cell005 :
    qlt (7, 16) (113, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (7, 16) (113, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_006 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_006_b = true := by
  simp only [q2F_arc1_006_b, cellsOK, root088_m3_q2F_arc1_006_cell000.1, root088_m3_q2F_arc1_006_cell000.2, root088_m3_q2F_arc1_006_cell001.1, root088_m3_q2F_arc1_006_cell001.2, root088_m3_q2F_arc1_006_cell002.1, root088_m3_q2F_arc1_006_cell002.2, root088_m3_q2F_arc1_006_cell003.1, root088_m3_q2F_arc1_006_cell003.2, root088_m3_q2F_arc1_006_cell004.1, root088_m3_q2F_arc1_006_cell004.2, root088_m3_q2F_arc1_006_cell005.1, root088_m3_q2F_arc1_006_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
