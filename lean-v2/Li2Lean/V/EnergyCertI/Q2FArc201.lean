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

/-- Breakpoints of cells 42..47 of piece `arc2` (q = 2). -/
def q2F_arc2_007_b : List QF := [
  (21, 128), (43, 256), (11, 64), (45, 256),
  (23, 128), (47, 256), (3, 16)]

private theorem root088_m3_q2F_arc2_007_cell000 :
    qlt (21, 128) (43, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (21, 128) (43, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_007_cell001 :
    qlt (43, 256) (11, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (43, 256) (11, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_007_cell002 :
    qlt (11, 64) (45, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (11, 64) (45, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_007_cell003 :
    qlt (45, 256) (23, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (45, 256) (23, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_007_cell004 :
    qlt (23, 128) (47, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (23, 128) (47, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_007_cell005 :
    qlt (47, 256) (3, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (47, 256) (3, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_007 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_007_b = true := by
  simp only [q2F_arc2_007_b, cellsOK, root088_m3_q2F_arc2_007_cell000.1, root088_m3_q2F_arc2_007_cell000.2, root088_m3_q2F_arc2_007_cell001.1, root088_m3_q2F_arc2_007_cell001.2, root088_m3_q2F_arc2_007_cell002.1, root088_m3_q2F_arc2_007_cell002.2, root088_m3_q2F_arc2_007_cell003.1, root088_m3_q2F_arc2_007_cell003.2, root088_m3_q2F_arc2_007_cell004.1, root088_m3_q2F_arc2_007_cell004.2, root088_m3_q2F_arc2_007_cell005.1, root088_m3_q2F_arc2_007_cell005.2, Bool.true_and]

/-- Breakpoints of cells 48..53 of piece `arc2` (q = 2). -/
def q2F_arc2_008_b : List QF := [
  (3, 16), (49, 256), (25, 128), (51, 256),
  (13, 64), (53, 256), (27, 128)]

private theorem root088_m3_q2F_arc2_008_cell000 :
    qlt (3, 16) (49, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (3, 16) (49, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_008_cell001 :
    qlt (49, 256) (25, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (49, 256) (25, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_008_cell002 :
    qlt (25, 128) (51, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (25, 128) (51, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_008_cell003 :
    qlt (51, 256) (13, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (51, 256) (13, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_008_cell004 :
    qlt (13, 64) (53, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (13, 64) (53, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_008_cell005 :
    qlt (53, 256) (27, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (53, 256) (27, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_008 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_008_b = true := by
  simp only [q2F_arc2_008_b, cellsOK, root088_m3_q2F_arc2_008_cell000.1, root088_m3_q2F_arc2_008_cell000.2, root088_m3_q2F_arc2_008_cell001.1, root088_m3_q2F_arc2_008_cell001.2, root088_m3_q2F_arc2_008_cell002.1, root088_m3_q2F_arc2_008_cell002.2, root088_m3_q2F_arc2_008_cell003.1, root088_m3_q2F_arc2_008_cell003.2, root088_m3_q2F_arc2_008_cell004.1, root088_m3_q2F_arc2_008_cell004.2, root088_m3_q2F_arc2_008_cell005.1, root088_m3_q2F_arc2_008_cell005.2, Bool.true_and]

/-- Breakpoints of cells 54..59 of piece `arc2` (q = 2). -/
def q2F_arc2_009_b : List QF := [
  (27, 128), (55, 256), (7, 32), (57, 256),
  (29, 128), (59, 256), (15, 64)]

private theorem root088_m3_q2F_arc2_009_cell000 :
    qlt (27, 128) (55, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (27, 128) (55, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_009_cell001 :
    qlt (55, 256) (7, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (55, 256) (7, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_009_cell002 :
    qlt (7, 32) (57, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (7, 32) (57, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_009_cell003 :
    qlt (57, 256) (29, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (57, 256) (29, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_009_cell004 :
    qlt (29, 128) (59, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (29, 128) (59, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_009_cell005 :
    qlt (59, 256) (15, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (59, 256) (15, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_009 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_009_b = true := by
  simp only [q2F_arc2_009_b, cellsOK, root088_m3_q2F_arc2_009_cell000.1, root088_m3_q2F_arc2_009_cell000.2, root088_m3_q2F_arc2_009_cell001.1, root088_m3_q2F_arc2_009_cell001.2, root088_m3_q2F_arc2_009_cell002.1, root088_m3_q2F_arc2_009_cell002.2, root088_m3_q2F_arc2_009_cell003.1, root088_m3_q2F_arc2_009_cell003.2, root088_m3_q2F_arc2_009_cell004.1, root088_m3_q2F_arc2_009_cell004.2, root088_m3_q2F_arc2_009_cell005.1, root088_m3_q2F_arc2_009_cell005.2, Bool.true_and]

/-- Breakpoints of cells 60..65 of piece `arc2` (q = 2). -/
def q2F_arc2_010_b : List QF := [
  (15, 64), (61, 256), (31, 128), (63, 256),
  (1, 4), (65, 256), (33, 128)]

private theorem root088_m3_q2F_arc2_010_cell000 :
    qlt (15, 64) (61, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (15, 64) (61, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_010_cell001 :
    qlt (61, 256) (31, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (61, 256) (31, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_010_cell002 :
    qlt (31, 128) (63, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (31, 128) (63, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_010_cell003 :
    qlt (63, 256) (1, 4) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (63, 256) (1, 4)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_010_cell004 :
    qlt (1, 4) (65, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (1, 4) (65, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_010_cell005 :
    qlt (65, 256) (33, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (65, 256) (33, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_010 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_010_b = true := by
  simp only [q2F_arc2_010_b, cellsOK, root088_m3_q2F_arc2_010_cell000.1, root088_m3_q2F_arc2_010_cell000.2, root088_m3_q2F_arc2_010_cell001.1, root088_m3_q2F_arc2_010_cell001.2, root088_m3_q2F_arc2_010_cell002.1, root088_m3_q2F_arc2_010_cell002.2, root088_m3_q2F_arc2_010_cell003.1, root088_m3_q2F_arc2_010_cell003.2, root088_m3_q2F_arc2_010_cell004.1, root088_m3_q2F_arc2_010_cell004.2, root088_m3_q2F_arc2_010_cell005.1, root088_m3_q2F_arc2_010_cell005.2, Bool.true_and]

/-- Breakpoints of cells 66..71 of piece `arc2` (q = 2). -/
def q2F_arc2_011_b : List QF := [
  (33, 128), (67, 256), (17, 64), (69, 256),
  (35, 128), (71, 256), (9, 32)]

private theorem root088_m3_q2F_arc2_011_cell000 :
    qlt (33, 128) (67, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (33, 128) (67, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_011_cell001 :
    qlt (67, 256) (17, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (67, 256) (17, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_011_cell002 :
    qlt (17, 64) (69, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (17, 64) (69, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_011_cell003 :
    qlt (69, 256) (35, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (69, 256) (35, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_011_cell004 :
    qlt (35, 128) (71, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (35, 128) (71, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_011_cell005 :
    qlt (71, 256) (9, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (71, 256) (9, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_011 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_011_b = true := by
  simp only [q2F_arc2_011_b, cellsOK, root088_m3_q2F_arc2_011_cell000.1, root088_m3_q2F_arc2_011_cell000.2, root088_m3_q2F_arc2_011_cell001.1, root088_m3_q2F_arc2_011_cell001.2, root088_m3_q2F_arc2_011_cell002.1, root088_m3_q2F_arc2_011_cell002.2, root088_m3_q2F_arc2_011_cell003.1, root088_m3_q2F_arc2_011_cell003.2, root088_m3_q2F_arc2_011_cell004.1, root088_m3_q2F_arc2_011_cell004.2, root088_m3_q2F_arc2_011_cell005.1, root088_m3_q2F_arc2_011_cell005.2, Bool.true_and]

/-- Breakpoints of cells 72..77 of piece `arc2` (q = 2). -/
def q2F_arc2_012_b : List QF := [
  (9, 32), (73, 256), (37, 128), (75, 256),
  (19, 64), (77, 256), (39, 128)]

private theorem root088_m3_q2F_arc2_012_cell000 :
    qlt (9, 32) (73, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (9, 32) (73, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_012_cell001 :
    qlt (73, 256) (37, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (73, 256) (37, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_012_cell002 :
    qlt (37, 128) (75, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (37, 128) (75, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_012_cell003 :
    qlt (75, 256) (19, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (75, 256) (19, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_012_cell004 :
    qlt (19, 64) (77, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (19, 64) (77, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_012_cell005 :
    qlt (77, 256) (39, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (77, 256) (39, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_012 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_012_b = true := by
  simp only [q2F_arc2_012_b, cellsOK, root088_m3_q2F_arc2_012_cell000.1, root088_m3_q2F_arc2_012_cell000.2, root088_m3_q2F_arc2_012_cell001.1, root088_m3_q2F_arc2_012_cell001.2, root088_m3_q2F_arc2_012_cell002.1, root088_m3_q2F_arc2_012_cell002.2, root088_m3_q2F_arc2_012_cell003.1, root088_m3_q2F_arc2_012_cell003.2, root088_m3_q2F_arc2_012_cell004.1, root088_m3_q2F_arc2_012_cell004.2, root088_m3_q2F_arc2_012_cell005.1, root088_m3_q2F_arc2_012_cell005.2, Bool.true_and]

/-- Breakpoints of cells 78..83 of piece `arc2` (q = 2). -/
def q2F_arc2_013_b : List QF := [
  (39, 128), (79, 256), (5, 16), (81, 256),
  (41, 128), (83, 256), (21, 64)]

private theorem root088_m3_q2F_arc2_013_cell000 :
    qlt (39, 128) (79, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (39, 128) (79, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_013_cell001 :
    qlt (79, 256) (5, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (79, 256) (5, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_013_cell002 :
    qlt (5, 16) (81, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (5, 16) (81, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_013_cell003 :
    qlt (81, 256) (41, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (81, 256) (41, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_013_cell004 :
    qlt (41, 128) (83, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (41, 128) (83, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_013_cell005 :
    qlt (83, 256) (21, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (83, 256) (21, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_013 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_013_b = true := by
  simp only [q2F_arc2_013_b, cellsOK, root088_m3_q2F_arc2_013_cell000.1, root088_m3_q2F_arc2_013_cell000.2, root088_m3_q2F_arc2_013_cell001.1, root088_m3_q2F_arc2_013_cell001.2, root088_m3_q2F_arc2_013_cell002.1, root088_m3_q2F_arc2_013_cell002.2, root088_m3_q2F_arc2_013_cell003.1, root088_m3_q2F_arc2_013_cell003.2, root088_m3_q2F_arc2_013_cell004.1, root088_m3_q2F_arc2_013_cell004.2, root088_m3_q2F_arc2_013_cell005.1, root088_m3_q2F_arc2_013_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
