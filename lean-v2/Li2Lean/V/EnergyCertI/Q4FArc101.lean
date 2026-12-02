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

/-- Breakpoints of cells 42..47 of piece `arc1` (q = 4). -/
def q4F_arc1_007_b : List QF := [
  (141, 256), (71, 128), (143, 256), (9, 16),
  (145, 256), (73, 128), (147, 256)]

private theorem root088_m3_q4F_arc1_007_cell000 :
    qlt (141, 256) (71, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (141, 256) (71, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_007_cell001 :
    qlt (71, 128) (143, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (71, 128) (143, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_007_cell002 :
    qlt (143, 256) (9, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (143, 256) (9, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_007_cell003 :
    qlt (9, 16) (145, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (9, 16) (145, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_007_cell004 :
    qlt (145, 256) (73, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (145, 256) (73, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_007_cell005 :
    qlt (73, 128) (147, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (73, 128) (147, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_007 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_007_b = true := by
  simp only [q4F_arc1_007_b, cellsOK, root088_m3_q4F_arc1_007_cell000.1, root088_m3_q4F_arc1_007_cell000.2, root088_m3_q4F_arc1_007_cell001.1, root088_m3_q4F_arc1_007_cell001.2, root088_m3_q4F_arc1_007_cell002.1, root088_m3_q4F_arc1_007_cell002.2, root088_m3_q4F_arc1_007_cell003.1, root088_m3_q4F_arc1_007_cell003.2, root088_m3_q4F_arc1_007_cell004.1, root088_m3_q4F_arc1_007_cell004.2, root088_m3_q4F_arc1_007_cell005.1, root088_m3_q4F_arc1_007_cell005.2, Bool.true_and]

/-- Breakpoints of cells 48..53 of piece `arc1` (q = 4). -/
def q4F_arc1_008_b : List QF := [
  (147, 256), (37, 64), (149, 256), (75, 128),
  (151, 256), (19, 32), (153, 256)]

private theorem root088_m3_q4F_arc1_008_cell000 :
    qlt (147, 256) (37, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (147, 256) (37, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_008_cell001 :
    qlt (37, 64) (149, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (37, 64) (149, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_008_cell002 :
    qlt (149, 256) (75, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (149, 256) (75, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_008_cell003 :
    qlt (75, 128) (151, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (75, 128) (151, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_008_cell004 :
    qlt (151, 256) (19, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (151, 256) (19, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_008_cell005 :
    qlt (19, 32) (153, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (19, 32) (153, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_008 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_008_b = true := by
  simp only [q4F_arc1_008_b, cellsOK, root088_m3_q4F_arc1_008_cell000.1, root088_m3_q4F_arc1_008_cell000.2, root088_m3_q4F_arc1_008_cell001.1, root088_m3_q4F_arc1_008_cell001.2, root088_m3_q4F_arc1_008_cell002.1, root088_m3_q4F_arc1_008_cell002.2, root088_m3_q4F_arc1_008_cell003.1, root088_m3_q4F_arc1_008_cell003.2, root088_m3_q4F_arc1_008_cell004.1, root088_m3_q4F_arc1_008_cell004.2, root088_m3_q4F_arc1_008_cell005.1, root088_m3_q4F_arc1_008_cell005.2, Bool.true_and]

/-- Breakpoints of cells 54..59 of piece `arc1` (q = 4). -/
def q4F_arc1_009_b : List QF := [
  (153, 256), (77, 128), (155, 256), (39, 64),
  (157, 256), (79, 128), (159, 256)]

private theorem root088_m3_q4F_arc1_009_cell000 :
    qlt (153, 256) (77, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (153, 256) (77, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_009_cell001 :
    qlt (77, 128) (155, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (77, 128) (155, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_009_cell002 :
    qlt (155, 256) (39, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (155, 256) (39, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_009_cell003 :
    qlt (39, 64) (157, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (39, 64) (157, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_009_cell004 :
    qlt (157, 256) (79, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (157, 256) (79, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_009_cell005 :
    qlt (79, 128) (159, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (79, 128) (159, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_009 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_009_b = true := by
  simp only [q4F_arc1_009_b, cellsOK, root088_m3_q4F_arc1_009_cell000.1, root088_m3_q4F_arc1_009_cell000.2, root088_m3_q4F_arc1_009_cell001.1, root088_m3_q4F_arc1_009_cell001.2, root088_m3_q4F_arc1_009_cell002.1, root088_m3_q4F_arc1_009_cell002.2, root088_m3_q4F_arc1_009_cell003.1, root088_m3_q4F_arc1_009_cell003.2, root088_m3_q4F_arc1_009_cell004.1, root088_m3_q4F_arc1_009_cell004.2, root088_m3_q4F_arc1_009_cell005.1, root088_m3_q4F_arc1_009_cell005.2, Bool.true_and]

/-- Breakpoints of cells 60..65 of piece `arc1` (q = 4). -/
def q4F_arc1_010_b : List QF := [
  (159, 256), (5, 8), (161, 256), (81, 128),
  (163, 256), (41, 64), (165, 256)]

private theorem root088_m3_q4F_arc1_010_cell000 :
    qlt (159, 256) (5, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (159, 256) (5, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_010_cell001 :
    qlt (5, 8) (161, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (5, 8) (161, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_010_cell002 :
    qlt (161, 256) (81, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (161, 256) (81, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_010_cell003 :
    qlt (81, 128) (163, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (81, 128) (163, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_010_cell004 :
    qlt (163, 256) (41, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (163, 256) (41, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_010_cell005 :
    qlt (41, 64) (165, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (41, 64) (165, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_010 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_010_b = true := by
  simp only [q4F_arc1_010_b, cellsOK, root088_m3_q4F_arc1_010_cell000.1, root088_m3_q4F_arc1_010_cell000.2, root088_m3_q4F_arc1_010_cell001.1, root088_m3_q4F_arc1_010_cell001.2, root088_m3_q4F_arc1_010_cell002.1, root088_m3_q4F_arc1_010_cell002.2, root088_m3_q4F_arc1_010_cell003.1, root088_m3_q4F_arc1_010_cell003.2, root088_m3_q4F_arc1_010_cell004.1, root088_m3_q4F_arc1_010_cell004.2, root088_m3_q4F_arc1_010_cell005.1, root088_m3_q4F_arc1_010_cell005.2, Bool.true_and]

/-- Breakpoints of cells 66..71 of piece `arc1` (q = 4). -/
def q4F_arc1_011_b : List QF := [
  (165, 256), (83, 128), (167, 256), (21, 32),
  (169, 256), (85, 128), (171, 256)]

private theorem root088_m3_q4F_arc1_011_cell000 :
    qlt (165, 256) (83, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (165, 256) (83, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_011_cell001 :
    qlt (83, 128) (167, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (83, 128) (167, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_011_cell002 :
    qlt (167, 256) (21, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (167, 256) (21, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_011_cell003 :
    qlt (21, 32) (169, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (21, 32) (169, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_011_cell004 :
    qlt (169, 256) (85, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (169, 256) (85, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_011_cell005 :
    qlt (85, 128) (171, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (85, 128) (171, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_011 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_011_b = true := by
  simp only [q4F_arc1_011_b, cellsOK, root088_m3_q4F_arc1_011_cell000.1, root088_m3_q4F_arc1_011_cell000.2, root088_m3_q4F_arc1_011_cell001.1, root088_m3_q4F_arc1_011_cell001.2, root088_m3_q4F_arc1_011_cell002.1, root088_m3_q4F_arc1_011_cell002.2, root088_m3_q4F_arc1_011_cell003.1, root088_m3_q4F_arc1_011_cell003.2, root088_m3_q4F_arc1_011_cell004.1, root088_m3_q4F_arc1_011_cell004.2, root088_m3_q4F_arc1_011_cell005.1, root088_m3_q4F_arc1_011_cell005.2, Bool.true_and]

/-- Breakpoints of cells 72..77 of piece `arc1` (q = 4). -/
def q4F_arc1_012_b : List QF := [
  (171, 256), (43, 64), (173, 256), (87, 128),
  (175, 256), (11, 16), (177, 256)]

private theorem root088_m3_q4F_arc1_012_cell000 :
    qlt (171, 256) (43, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (171, 256) (43, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_012_cell001 :
    qlt (43, 64) (173, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (43, 64) (173, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_012_cell002 :
    qlt (173, 256) (87, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (173, 256) (87, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_012_cell003 :
    qlt (87, 128) (175, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (87, 128) (175, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_012_cell004 :
    qlt (175, 256) (11, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (175, 256) (11, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_012_cell005 :
    qlt (11, 16) (177, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (11, 16) (177, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_012 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_012_b = true := by
  simp only [q4F_arc1_012_b, cellsOK, root088_m3_q4F_arc1_012_cell000.1, root088_m3_q4F_arc1_012_cell000.2, root088_m3_q4F_arc1_012_cell001.1, root088_m3_q4F_arc1_012_cell001.2, root088_m3_q4F_arc1_012_cell002.1, root088_m3_q4F_arc1_012_cell002.2, root088_m3_q4F_arc1_012_cell003.1, root088_m3_q4F_arc1_012_cell003.2, root088_m3_q4F_arc1_012_cell004.1, root088_m3_q4F_arc1_012_cell004.2, root088_m3_q4F_arc1_012_cell005.1, root088_m3_q4F_arc1_012_cell005.2, Bool.true_and]

/-- Breakpoints of cells 78..83 of piece `arc1` (q = 4). -/
def q4F_arc1_013_b : List QF := [
  (177, 256), (89, 128), (179, 256), (45, 64),
  (181, 256), (91, 128), (183, 256)]

private theorem root088_m3_q4F_arc1_013_cell000 :
    qlt (177, 256) (89, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (177, 256) (89, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_013_cell001 :
    qlt (89, 128) (179, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (89, 128) (179, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_013_cell002 :
    qlt (179, 256) (45, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (179, 256) (45, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_013_cell003 :
    qlt (45, 64) (181, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (45, 64) (181, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_013_cell004 :
    qlt (181, 256) (91, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (181, 256) (91, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_013_cell005 :
    qlt (91, 128) (183, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (91, 128) (183, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_013 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_013_b = true := by
  simp only [q4F_arc1_013_b, cellsOK, root088_m3_q4F_arc1_013_cell000.1, root088_m3_q4F_arc1_013_cell000.2, root088_m3_q4F_arc1_013_cell001.1, root088_m3_q4F_arc1_013_cell001.2, root088_m3_q4F_arc1_013_cell002.1, root088_m3_q4F_arc1_013_cell002.2, root088_m3_q4F_arc1_013_cell003.1, root088_m3_q4F_arc1_013_cell003.2, root088_m3_q4F_arc1_013_cell004.1, root088_m3_q4F_arc1_013_cell004.2, root088_m3_q4F_arc1_013_cell005.1, root088_m3_q4F_arc1_013_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
