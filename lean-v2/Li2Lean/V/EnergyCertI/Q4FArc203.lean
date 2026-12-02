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

/-- Breakpoints of cells 126..131 of piece `arc2` (q = 4). -/
def q4F_arc2_021_b : List QF := [
  (63, 128), (127, 256), (1, 2), (129, 256),
  (65, 128), (131, 256), (33, 64)]

private theorem root088_m3_q4F_arc2_021_cell000 :
    qlt (63, 128) (127, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (63, 128) (127, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_021_cell001 :
    qlt (127, 256) (1, 2) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (127, 256) (1, 2)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_021_cell002 :
    qlt (1, 2) (129, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (1, 2) (129, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_021_cell003 :
    qlt (129, 256) (65, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (129, 256) (65, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_021_cell004 :
    qlt (65, 128) (131, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (65, 128) (131, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_021_cell005 :
    qlt (131, 256) (33, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (131, 256) (33, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_021 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_021_b = true := by
  simp only [q4F_arc2_021_b, cellsOK, root088_m3_q4F_arc2_021_cell000.1, root088_m3_q4F_arc2_021_cell000.2, root088_m3_q4F_arc2_021_cell001.1, root088_m3_q4F_arc2_021_cell001.2, root088_m3_q4F_arc2_021_cell002.1, root088_m3_q4F_arc2_021_cell002.2, root088_m3_q4F_arc2_021_cell003.1, root088_m3_q4F_arc2_021_cell003.2, root088_m3_q4F_arc2_021_cell004.1, root088_m3_q4F_arc2_021_cell004.2, root088_m3_q4F_arc2_021_cell005.1, root088_m3_q4F_arc2_021_cell005.2, Bool.true_and]

/-- Breakpoints of cells 132..137 of piece `arc2` (q = 4). -/
def q4F_arc2_022_b : List QF := [
  (33, 64), (133, 256), (67, 128), (135, 256),
  (17, 32), (137, 256), (69, 128)]

private theorem root088_m3_q4F_arc2_022_cell000 :
    qlt (33, 64) (133, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (33, 64) (133, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_022_cell001 :
    qlt (133, 256) (67, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (133, 256) (67, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_022_cell002 :
    qlt (67, 128) (135, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (67, 128) (135, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_022_cell003 :
    qlt (135, 256) (17, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (135, 256) (17, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_022_cell004 :
    qlt (17, 32) (137, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (17, 32) (137, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_022_cell005 :
    qlt (137, 256) (69, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (137, 256) (69, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_022 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_022_b = true := by
  simp only [q4F_arc2_022_b, cellsOK, root088_m3_q4F_arc2_022_cell000.1, root088_m3_q4F_arc2_022_cell000.2, root088_m3_q4F_arc2_022_cell001.1, root088_m3_q4F_arc2_022_cell001.2, root088_m3_q4F_arc2_022_cell002.1, root088_m3_q4F_arc2_022_cell002.2, root088_m3_q4F_arc2_022_cell003.1, root088_m3_q4F_arc2_022_cell003.2, root088_m3_q4F_arc2_022_cell004.1, root088_m3_q4F_arc2_022_cell004.2, root088_m3_q4F_arc2_022_cell005.1, root088_m3_q4F_arc2_022_cell005.2, Bool.true_and]

/-- Breakpoints of cells 138..143 of piece `arc2` (q = 4). -/
def q4F_arc2_023_b : List QF := [
  (69, 128), (139, 256), (35, 64), (141, 256),
  (71, 128), (143, 256), (9, 16)]

private theorem root088_m3_q4F_arc2_023_cell000 :
    qlt (69, 128) (139, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (69, 128) (139, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_023_cell001 :
    qlt (139, 256) (35, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (139, 256) (35, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_023_cell002 :
    qlt (35, 64) (141, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (35, 64) (141, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_023_cell003 :
    qlt (141, 256) (71, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (141, 256) (71, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_023_cell004 :
    qlt (71, 128) (143, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (71, 128) (143, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_023_cell005 :
    qlt (143, 256) (9, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (143, 256) (9, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_023 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_023_b = true := by
  simp only [q4F_arc2_023_b, cellsOK, root088_m3_q4F_arc2_023_cell000.1, root088_m3_q4F_arc2_023_cell000.2, root088_m3_q4F_arc2_023_cell001.1, root088_m3_q4F_arc2_023_cell001.2, root088_m3_q4F_arc2_023_cell002.1, root088_m3_q4F_arc2_023_cell002.2, root088_m3_q4F_arc2_023_cell003.1, root088_m3_q4F_arc2_023_cell003.2, root088_m3_q4F_arc2_023_cell004.1, root088_m3_q4F_arc2_023_cell004.2, root088_m3_q4F_arc2_023_cell005.1, root088_m3_q4F_arc2_023_cell005.2, Bool.true_and]

/-- Breakpoints of cells 144..149 of piece `arc2` (q = 4). -/
def q4F_arc2_024_b : List QF := [
  (9, 16), (145, 256), (73, 128), (147, 256),
  (37, 64), (149, 256), (75, 128)]

private theorem root088_m3_q4F_arc2_024_cell000 :
    qlt (9, 16) (145, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (9, 16) (145, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_024_cell001 :
    qlt (145, 256) (73, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (145, 256) (73, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_024_cell002 :
    qlt (73, 128) (147, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (73, 128) (147, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_024_cell003 :
    qlt (147, 256) (37, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (147, 256) (37, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_024_cell004 :
    qlt (37, 64) (149, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (37, 64) (149, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_024_cell005 :
    qlt (149, 256) (75, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (149, 256) (75, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_024 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_024_b = true := by
  simp only [q4F_arc2_024_b, cellsOK, root088_m3_q4F_arc2_024_cell000.1, root088_m3_q4F_arc2_024_cell000.2, root088_m3_q4F_arc2_024_cell001.1, root088_m3_q4F_arc2_024_cell001.2, root088_m3_q4F_arc2_024_cell002.1, root088_m3_q4F_arc2_024_cell002.2, root088_m3_q4F_arc2_024_cell003.1, root088_m3_q4F_arc2_024_cell003.2, root088_m3_q4F_arc2_024_cell004.1, root088_m3_q4F_arc2_024_cell004.2, root088_m3_q4F_arc2_024_cell005.1, root088_m3_q4F_arc2_024_cell005.2, Bool.true_and]

/-- Breakpoints of cells 150..155 of piece `arc2` (q = 4). -/
def q4F_arc2_025_b : List QF := [
  (75, 128), (151, 256), (19, 32), (153, 256),
  (77, 128), (155, 256), (39, 64)]

private theorem root088_m3_q4F_arc2_025_cell000 :
    qlt (75, 128) (151, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (75, 128) (151, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_025_cell001 :
    qlt (151, 256) (19, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (151, 256) (19, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_025_cell002 :
    qlt (19, 32) (153, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (19, 32) (153, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_025_cell003 :
    qlt (153, 256) (77, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (153, 256) (77, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_025_cell004 :
    qlt (77, 128) (155, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (77, 128) (155, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_025_cell005 :
    qlt (155, 256) (39, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (155, 256) (39, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_025 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_025_b = true := by
  simp only [q4F_arc2_025_b, cellsOK, root088_m3_q4F_arc2_025_cell000.1, root088_m3_q4F_arc2_025_cell000.2, root088_m3_q4F_arc2_025_cell001.1, root088_m3_q4F_arc2_025_cell001.2, root088_m3_q4F_arc2_025_cell002.1, root088_m3_q4F_arc2_025_cell002.2, root088_m3_q4F_arc2_025_cell003.1, root088_m3_q4F_arc2_025_cell003.2, root088_m3_q4F_arc2_025_cell004.1, root088_m3_q4F_arc2_025_cell004.2, root088_m3_q4F_arc2_025_cell005.1, root088_m3_q4F_arc2_025_cell005.2, Bool.true_and]

/-- Breakpoints of cells 156..161 of piece `arc2` (q = 4). -/
def q4F_arc2_026_b : List QF := [
  (39, 64), (157, 256), (79, 128), (159, 256),
  (5, 8), (161, 256), (81, 128)]

private theorem root088_m3_q4F_arc2_026_cell000 :
    qlt (39, 64) (157, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (39, 64) (157, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_026_cell001 :
    qlt (157, 256) (79, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (157, 256) (79, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_026_cell002 :
    qlt (79, 128) (159, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (79, 128) (159, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_026_cell003 :
    qlt (159, 256) (5, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (159, 256) (5, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_026_cell004 :
    qlt (5, 8) (161, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (5, 8) (161, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_026_cell005 :
    qlt (161, 256) (81, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (161, 256) (81, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_026 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_026_b = true := by
  simp only [q4F_arc2_026_b, cellsOK, root088_m3_q4F_arc2_026_cell000.1, root088_m3_q4F_arc2_026_cell000.2, root088_m3_q4F_arc2_026_cell001.1, root088_m3_q4F_arc2_026_cell001.2, root088_m3_q4F_arc2_026_cell002.1, root088_m3_q4F_arc2_026_cell002.2, root088_m3_q4F_arc2_026_cell003.1, root088_m3_q4F_arc2_026_cell003.2, root088_m3_q4F_arc2_026_cell004.1, root088_m3_q4F_arc2_026_cell004.2, root088_m3_q4F_arc2_026_cell005.1, root088_m3_q4F_arc2_026_cell005.2, Bool.true_and]

/-- Breakpoints of cells 162..167 of piece `arc2` (q = 4). -/
def q4F_arc2_027_b : List QF := [
  (81, 128), (163, 256), (41, 64), (165, 256),
  (83, 128), (167, 256), (21, 32)]

private theorem root088_m3_q4F_arc2_027_cell000 :
    qlt (81, 128) (163, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (81, 128) (163, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_027_cell001 :
    qlt (163, 256) (41, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (163, 256) (41, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_027_cell002 :
    qlt (41, 64) (165, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (41, 64) (165, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_027_cell003 :
    qlt (165, 256) (83, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (165, 256) (83, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_027_cell004 :
    qlt (83, 128) (167, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (83, 128) (167, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc2_027_cell005 :
    qlt (167, 256) (21, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc2) (167, 256) (21, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc2_027 :
    cellsOK (fieldUB q4D 4 vLogRF .arc2) (kzQ 4) q4F_arc2_027_b = true := by
  simp only [q4F_arc2_027_b, cellsOK, root088_m3_q4F_arc2_027_cell000.1, root088_m3_q4F_arc2_027_cell000.2, root088_m3_q4F_arc2_027_cell001.1, root088_m3_q4F_arc2_027_cell001.2, root088_m3_q4F_arc2_027_cell002.1, root088_m3_q4F_arc2_027_cell002.2, root088_m3_q4F_arc2_027_cell003.1, root088_m3_q4F_arc2_027_cell003.2, root088_m3_q4F_arc2_027_cell004.1, root088_m3_q4F_arc2_027_cell004.2, root088_m3_q4F_arc2_027_cell005.1, root088_m3_q4F_arc2_027_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
