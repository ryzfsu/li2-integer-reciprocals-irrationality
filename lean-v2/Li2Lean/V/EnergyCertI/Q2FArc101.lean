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

/-- Breakpoints of cells 42..47 of piece `arc1` (q = 2). -/
def q2F_arc1_007_b : List QF := [
  (113, 256), (57, 128), (115, 256), (29, 64),
  (117, 256), (59, 128), (119, 256)]

private theorem root088_m3_q2F_arc1_007_cell000 :
    qlt (113, 256) (57, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (113, 256) (57, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_007_cell001 :
    qlt (57, 128) (115, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (57, 128) (115, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_007_cell002 :
    qlt (115, 256) (29, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (115, 256) (29, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_007_cell003 :
    qlt (29, 64) (117, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (29, 64) (117, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_007_cell004 :
    qlt (117, 256) (59, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (117, 256) (59, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_007_cell005 :
    qlt (59, 128) (119, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (59, 128) (119, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_007 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_007_b = true := by
  simp only [q2F_arc1_007_b, cellsOK, root088_m3_q2F_arc1_007_cell000.1, root088_m3_q2F_arc1_007_cell000.2, root088_m3_q2F_arc1_007_cell001.1, root088_m3_q2F_arc1_007_cell001.2, root088_m3_q2F_arc1_007_cell002.1, root088_m3_q2F_arc1_007_cell002.2, root088_m3_q2F_arc1_007_cell003.1, root088_m3_q2F_arc1_007_cell003.2, root088_m3_q2F_arc1_007_cell004.1, root088_m3_q2F_arc1_007_cell004.2, root088_m3_q2F_arc1_007_cell005.1, root088_m3_q2F_arc1_007_cell005.2, Bool.true_and]

/-- Breakpoints of cells 48..53 of piece `arc1` (q = 2). -/
def q2F_arc1_008_b : List QF := [
  (119, 256), (15, 32), (121, 256), (61, 128),
  (123, 256), (31, 64), (125, 256)]

private theorem root088_m3_q2F_arc1_008_cell000 :
    qlt (119, 256) (15, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (119, 256) (15, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_008_cell001 :
    qlt (15, 32) (121, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (15, 32) (121, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_008_cell002 :
    qlt (121, 256) (61, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (121, 256) (61, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_008_cell003 :
    qlt (61, 128) (123, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (61, 128) (123, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_008_cell004 :
    qlt (123, 256) (31, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (123, 256) (31, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_008_cell005 :
    qlt (31, 64) (125, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (31, 64) (125, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_008 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_008_b = true := by
  simp only [q2F_arc1_008_b, cellsOK, root088_m3_q2F_arc1_008_cell000.1, root088_m3_q2F_arc1_008_cell000.2, root088_m3_q2F_arc1_008_cell001.1, root088_m3_q2F_arc1_008_cell001.2, root088_m3_q2F_arc1_008_cell002.1, root088_m3_q2F_arc1_008_cell002.2, root088_m3_q2F_arc1_008_cell003.1, root088_m3_q2F_arc1_008_cell003.2, root088_m3_q2F_arc1_008_cell004.1, root088_m3_q2F_arc1_008_cell004.2, root088_m3_q2F_arc1_008_cell005.1, root088_m3_q2F_arc1_008_cell005.2, Bool.true_and]

/-- Breakpoints of cells 54..59 of piece `arc1` (q = 2). -/
def q2F_arc1_009_b : List QF := [
  (125, 256), (63, 128), (127, 256), (1, 2),
  (129, 256), (65, 128), (131, 256)]

private theorem root088_m3_q2F_arc1_009_cell000 :
    qlt (125, 256) (63, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (125, 256) (63, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_009_cell001 :
    qlt (63, 128) (127, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (63, 128) (127, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_009_cell002 :
    qlt (127, 256) (1, 2) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (127, 256) (1, 2)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_009_cell003 :
    qlt (1, 2) (129, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (1, 2) (129, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_009_cell004 :
    qlt (129, 256) (65, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (129, 256) (65, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_009_cell005 :
    qlt (65, 128) (131, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (65, 128) (131, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_009 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_009_b = true := by
  simp only [q2F_arc1_009_b, cellsOK, root088_m3_q2F_arc1_009_cell000.1, root088_m3_q2F_arc1_009_cell000.2, root088_m3_q2F_arc1_009_cell001.1, root088_m3_q2F_arc1_009_cell001.2, root088_m3_q2F_arc1_009_cell002.1, root088_m3_q2F_arc1_009_cell002.2, root088_m3_q2F_arc1_009_cell003.1, root088_m3_q2F_arc1_009_cell003.2, root088_m3_q2F_arc1_009_cell004.1, root088_m3_q2F_arc1_009_cell004.2, root088_m3_q2F_arc1_009_cell005.1, root088_m3_q2F_arc1_009_cell005.2, Bool.true_and]

/-- Breakpoints of cells 60..65 of piece `arc1` (q = 2). -/
def q2F_arc1_010_b : List QF := [
  (131, 256), (33, 64), (133, 256), (67, 128),
  (135, 256), (17, 32), (137, 256)]

private theorem root088_m3_q2F_arc1_010_cell000 :
    qlt (131, 256) (33, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (131, 256) (33, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_010_cell001 :
    qlt (33, 64) (133, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (33, 64) (133, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_010_cell002 :
    qlt (133, 256) (67, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (133, 256) (67, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_010_cell003 :
    qlt (67, 128) (135, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (67, 128) (135, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_010_cell004 :
    qlt (135, 256) (17, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (135, 256) (17, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_010_cell005 :
    qlt (17, 32) (137, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (17, 32) (137, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_010 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_010_b = true := by
  simp only [q2F_arc1_010_b, cellsOK, root088_m3_q2F_arc1_010_cell000.1, root088_m3_q2F_arc1_010_cell000.2, root088_m3_q2F_arc1_010_cell001.1, root088_m3_q2F_arc1_010_cell001.2, root088_m3_q2F_arc1_010_cell002.1, root088_m3_q2F_arc1_010_cell002.2, root088_m3_q2F_arc1_010_cell003.1, root088_m3_q2F_arc1_010_cell003.2, root088_m3_q2F_arc1_010_cell004.1, root088_m3_q2F_arc1_010_cell004.2, root088_m3_q2F_arc1_010_cell005.1, root088_m3_q2F_arc1_010_cell005.2, Bool.true_and]

/-- Breakpoints of cells 66..71 of piece `arc1` (q = 2). -/
def q2F_arc1_011_b : List QF := [
  (137, 256), (69, 128), (139, 256), (35, 64),
  (141, 256), (71, 128), (143, 256)]

private theorem root088_m3_q2F_arc1_011_cell000 :
    qlt (137, 256) (69, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (137, 256) (69, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_011_cell001 :
    qlt (69, 128) (139, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (69, 128) (139, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_011_cell002 :
    qlt (139, 256) (35, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (139, 256) (35, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_011_cell003 :
    qlt (35, 64) (141, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (35, 64) (141, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_011_cell004 :
    qlt (141, 256) (71, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (141, 256) (71, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_011_cell005 :
    qlt (71, 128) (143, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (71, 128) (143, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_011 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_011_b = true := by
  simp only [q2F_arc1_011_b, cellsOK, root088_m3_q2F_arc1_011_cell000.1, root088_m3_q2F_arc1_011_cell000.2, root088_m3_q2F_arc1_011_cell001.1, root088_m3_q2F_arc1_011_cell001.2, root088_m3_q2F_arc1_011_cell002.1, root088_m3_q2F_arc1_011_cell002.2, root088_m3_q2F_arc1_011_cell003.1, root088_m3_q2F_arc1_011_cell003.2, root088_m3_q2F_arc1_011_cell004.1, root088_m3_q2F_arc1_011_cell004.2, root088_m3_q2F_arc1_011_cell005.1, root088_m3_q2F_arc1_011_cell005.2, Bool.true_and]

/-- Breakpoints of cells 72..77 of piece `arc1` (q = 2). -/
def q2F_arc1_012_b : List QF := [
  (143, 256), (9, 16), (145, 256), (73, 128),
  (147, 256), (37, 64), (149, 256)]

private theorem root088_m3_q2F_arc1_012_cell000 :
    qlt (143, 256) (9, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (143, 256) (9, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_012_cell001 :
    qlt (9, 16) (145, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (9, 16) (145, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_012_cell002 :
    qlt (145, 256) (73, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (145, 256) (73, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_012_cell003 :
    qlt (73, 128) (147, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (73, 128) (147, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_012_cell004 :
    qlt (147, 256) (37, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (147, 256) (37, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_012_cell005 :
    qlt (37, 64) (149, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (37, 64) (149, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_012 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_012_b = true := by
  simp only [q2F_arc1_012_b, cellsOK, root088_m3_q2F_arc1_012_cell000.1, root088_m3_q2F_arc1_012_cell000.2, root088_m3_q2F_arc1_012_cell001.1, root088_m3_q2F_arc1_012_cell001.2, root088_m3_q2F_arc1_012_cell002.1, root088_m3_q2F_arc1_012_cell002.2, root088_m3_q2F_arc1_012_cell003.1, root088_m3_q2F_arc1_012_cell003.2, root088_m3_q2F_arc1_012_cell004.1, root088_m3_q2F_arc1_012_cell004.2, root088_m3_q2F_arc1_012_cell005.1, root088_m3_q2F_arc1_012_cell005.2, Bool.true_and]

/-- Breakpoints of cells 78..83 of piece `arc1` (q = 2). -/
def q2F_arc1_013_b : List QF := [
  (149, 256), (75, 128), (151, 256), (19, 32),
  (153, 256), (77, 128), (155, 256)]

private theorem root088_m3_q2F_arc1_013_cell000 :
    qlt (149, 256) (75, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (149, 256) (75, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_013_cell001 :
    qlt (75, 128) (151, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (75, 128) (151, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_013_cell002 :
    qlt (151, 256) (19, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (151, 256) (19, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_013_cell003 :
    qlt (19, 32) (153, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (19, 32) (153, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_013_cell004 :
    qlt (153, 256) (77, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (153, 256) (77, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_013_cell005 :
    qlt (77, 128) (155, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (77, 128) (155, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_013 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_013_b = true := by
  simp only [q2F_arc1_013_b, cellsOK, root088_m3_q2F_arc1_013_cell000.1, root088_m3_q2F_arc1_013_cell000.2, root088_m3_q2F_arc1_013_cell001.1, root088_m3_q2F_arc1_013_cell001.2, root088_m3_q2F_arc1_013_cell002.1, root088_m3_q2F_arc1_013_cell002.2, root088_m3_q2F_arc1_013_cell003.1, root088_m3_q2F_arc1_013_cell003.2, root088_m3_q2F_arc1_013_cell004.1, root088_m3_q2F_arc1_013_cell004.2, root088_m3_q2F_arc1_013_cell005.1, root088_m3_q2F_arc1_013_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
