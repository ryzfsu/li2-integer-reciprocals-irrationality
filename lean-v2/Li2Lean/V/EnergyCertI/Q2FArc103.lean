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

/-- Breakpoints of cells 126..131 of piece `arc1` (q = 2). -/
def q2F_arc1_021_b : List QF := [
  (197, 256), (99, 128), (199, 256), (25, 32),
  (201, 256), (101, 128), (203, 256)]

private theorem root088_m3_q2F_arc1_021_cell000 :
    qlt (197, 256) (99, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (197, 256) (99, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_021_cell001 :
    qlt (99, 128) (199, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (99, 128) (199, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_021_cell002 :
    qlt (199, 256) (25, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (199, 256) (25, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_021_cell003 :
    qlt (25, 32) (201, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (25, 32) (201, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_021_cell004 :
    qlt (201, 256) (101, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (201, 256) (101, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_021_cell005 :
    qlt (101, 128) (203, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (101, 128) (203, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_021 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_021_b = true := by
  simp only [q2F_arc1_021_b, cellsOK, root088_m3_q2F_arc1_021_cell000.1, root088_m3_q2F_arc1_021_cell000.2, root088_m3_q2F_arc1_021_cell001.1, root088_m3_q2F_arc1_021_cell001.2, root088_m3_q2F_arc1_021_cell002.1, root088_m3_q2F_arc1_021_cell002.2, root088_m3_q2F_arc1_021_cell003.1, root088_m3_q2F_arc1_021_cell003.2, root088_m3_q2F_arc1_021_cell004.1, root088_m3_q2F_arc1_021_cell004.2, root088_m3_q2F_arc1_021_cell005.1, root088_m3_q2F_arc1_021_cell005.2, Bool.true_and]

/-- Breakpoints of cells 132..137 of piece `arc1` (q = 2). -/
def q2F_arc1_022_b : List QF := [
  (203, 256), (51, 64), (205, 256), (103, 128),
  (207, 256), (13, 16), (209, 256)]

private theorem root088_m3_q2F_arc1_022_cell000 :
    qlt (203, 256) (51, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (203, 256) (51, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_022_cell001 :
    qlt (51, 64) (205, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (51, 64) (205, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_022_cell002 :
    qlt (205, 256) (103, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (205, 256) (103, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_022_cell003 :
    qlt (103, 128) (207, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (103, 128) (207, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_022_cell004 :
    qlt (207, 256) (13, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (207, 256) (13, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_022_cell005 :
    qlt (13, 16) (209, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (13, 16) (209, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_022 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_022_b = true := by
  simp only [q2F_arc1_022_b, cellsOK, root088_m3_q2F_arc1_022_cell000.1, root088_m3_q2F_arc1_022_cell000.2, root088_m3_q2F_arc1_022_cell001.1, root088_m3_q2F_arc1_022_cell001.2, root088_m3_q2F_arc1_022_cell002.1, root088_m3_q2F_arc1_022_cell002.2, root088_m3_q2F_arc1_022_cell003.1, root088_m3_q2F_arc1_022_cell003.2, root088_m3_q2F_arc1_022_cell004.1, root088_m3_q2F_arc1_022_cell004.2, root088_m3_q2F_arc1_022_cell005.1, root088_m3_q2F_arc1_022_cell005.2, Bool.true_and]

/-- Breakpoints of cells 138..143 of piece `arc1` (q = 2). -/
def q2F_arc1_023_b : List QF := [
  (209, 256), (105, 128), (211, 256), (53, 64),
  (213, 256), (107, 128), (215, 256)]

private theorem root088_m3_q2F_arc1_023_cell000 :
    qlt (209, 256) (105, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (209, 256) (105, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_023_cell001 :
    qlt (105, 128) (211, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (105, 128) (211, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_023_cell002 :
    qlt (211, 256) (53, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (211, 256) (53, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_023_cell003 :
    qlt (53, 64) (213, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (53, 64) (213, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_023_cell004 :
    qlt (213, 256) (107, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (213, 256) (107, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_023_cell005 :
    qlt (107, 128) (215, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (107, 128) (215, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_023 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_023_b = true := by
  simp only [q2F_arc1_023_b, cellsOK, root088_m3_q2F_arc1_023_cell000.1, root088_m3_q2F_arc1_023_cell000.2, root088_m3_q2F_arc1_023_cell001.1, root088_m3_q2F_arc1_023_cell001.2, root088_m3_q2F_arc1_023_cell002.1, root088_m3_q2F_arc1_023_cell002.2, root088_m3_q2F_arc1_023_cell003.1, root088_m3_q2F_arc1_023_cell003.2, root088_m3_q2F_arc1_023_cell004.1, root088_m3_q2F_arc1_023_cell004.2, root088_m3_q2F_arc1_023_cell005.1, root088_m3_q2F_arc1_023_cell005.2, Bool.true_and]

/-- Breakpoints of cells 144..149 of piece `arc1` (q = 2). -/
def q2F_arc1_024_b : List QF := [
  (215, 256), (27, 32), (217, 256), (109, 128),
  (219, 256), (55, 64), (221, 256)]

private theorem root088_m3_q2F_arc1_024_cell000 :
    qlt (215, 256) (27, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (215, 256) (27, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_024_cell001 :
    qlt (27, 32) (217, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (27, 32) (217, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_024_cell002 :
    qlt (217, 256) (109, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (217, 256) (109, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_024_cell003 :
    qlt (109, 128) (219, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (109, 128) (219, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_024_cell004 :
    qlt (219, 256) (55, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (219, 256) (55, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_024_cell005 :
    qlt (55, 64) (221, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (55, 64) (221, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_024 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_024_b = true := by
  simp only [q2F_arc1_024_b, cellsOK, root088_m3_q2F_arc1_024_cell000.1, root088_m3_q2F_arc1_024_cell000.2, root088_m3_q2F_arc1_024_cell001.1, root088_m3_q2F_arc1_024_cell001.2, root088_m3_q2F_arc1_024_cell002.1, root088_m3_q2F_arc1_024_cell002.2, root088_m3_q2F_arc1_024_cell003.1, root088_m3_q2F_arc1_024_cell003.2, root088_m3_q2F_arc1_024_cell004.1, root088_m3_q2F_arc1_024_cell004.2, root088_m3_q2F_arc1_024_cell005.1, root088_m3_q2F_arc1_024_cell005.2, Bool.true_and]

/-- Breakpoints of cells 150..155 of piece `arc1` (q = 2). -/
def q2F_arc1_025_b : List QF := [
  (221, 256), (111, 128), (223, 256), (7, 8),
  (225, 256), (113, 128), (227, 256)]

private theorem root088_m3_q2F_arc1_025_cell000 :
    qlt (221, 256) (111, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (221, 256) (111, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_025_cell001 :
    qlt (111, 128) (223, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (111, 128) (223, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_025_cell002 :
    qlt (223, 256) (7, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (223, 256) (7, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_025_cell003 :
    qlt (7, 8) (225, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (7, 8) (225, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_025_cell004 :
    qlt (225, 256) (113, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (225, 256) (113, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_025_cell005 :
    qlt (113, 128) (227, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (113, 128) (227, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_025 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_025_b = true := by
  simp only [q2F_arc1_025_b, cellsOK, root088_m3_q2F_arc1_025_cell000.1, root088_m3_q2F_arc1_025_cell000.2, root088_m3_q2F_arc1_025_cell001.1, root088_m3_q2F_arc1_025_cell001.2, root088_m3_q2F_arc1_025_cell002.1, root088_m3_q2F_arc1_025_cell002.2, root088_m3_q2F_arc1_025_cell003.1, root088_m3_q2F_arc1_025_cell003.2, root088_m3_q2F_arc1_025_cell004.1, root088_m3_q2F_arc1_025_cell004.2, root088_m3_q2F_arc1_025_cell005.1, root088_m3_q2F_arc1_025_cell005.2, Bool.true_and]

/-- Breakpoints of cells 156..161 of piece `arc1` (q = 2). -/
def q2F_arc1_026_b : List QF := [
  (227, 256), (57, 64), (229, 256), (115, 128),
  (231, 256), (29, 32), (233, 256)]

private theorem root088_m3_q2F_arc1_026_cell000 :
    qlt (227, 256) (57, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (227, 256) (57, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_026_cell001 :
    qlt (57, 64) (229, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (57, 64) (229, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_026_cell002 :
    qlt (229, 256) (115, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (229, 256) (115, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_026_cell003 :
    qlt (115, 128) (231, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (115, 128) (231, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_026_cell004 :
    qlt (231, 256) (29, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (231, 256) (29, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_026_cell005 :
    qlt (29, 32) (233, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (29, 32) (233, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_026 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_026_b = true := by
  simp only [q2F_arc1_026_b, cellsOK, root088_m3_q2F_arc1_026_cell000.1, root088_m3_q2F_arc1_026_cell000.2, root088_m3_q2F_arc1_026_cell001.1, root088_m3_q2F_arc1_026_cell001.2, root088_m3_q2F_arc1_026_cell002.1, root088_m3_q2F_arc1_026_cell002.2, root088_m3_q2F_arc1_026_cell003.1, root088_m3_q2F_arc1_026_cell003.2, root088_m3_q2F_arc1_026_cell004.1, root088_m3_q2F_arc1_026_cell004.2, root088_m3_q2F_arc1_026_cell005.1, root088_m3_q2F_arc1_026_cell005.2, Bool.true_and]

/-- Breakpoints of cells 162..167 of piece `arc1` (q = 2). -/
def q2F_arc1_027_b : List QF := [
  (233, 256), (117, 128), (235, 256), (59, 64),
  (237, 256), (119, 128), (239, 256)]

private theorem root088_m3_q2F_arc1_027_cell000 :
    qlt (233, 256) (117, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (233, 256) (117, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_027_cell001 :
    qlt (117, 128) (235, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (117, 128) (235, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_027_cell002 :
    qlt (235, 256) (59, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (235, 256) (59, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_027_cell003 :
    qlt (59, 64) (237, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (59, 64) (237, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_027_cell004 :
    qlt (237, 256) (119, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (237, 256) (119, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_027_cell005 :
    qlt (119, 128) (239, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (119, 128) (239, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_027 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_027_b = true := by
  simp only [q2F_arc1_027_b, cellsOK, root088_m3_q2F_arc1_027_cell000.1, root088_m3_q2F_arc1_027_cell000.2, root088_m3_q2F_arc1_027_cell001.1, root088_m3_q2F_arc1_027_cell001.2, root088_m3_q2F_arc1_027_cell002.1, root088_m3_q2F_arc1_027_cell002.2, root088_m3_q2F_arc1_027_cell003.1, root088_m3_q2F_arc1_027_cell003.2, root088_m3_q2F_arc1_027_cell004.1, root088_m3_q2F_arc1_027_cell004.2, root088_m3_q2F_arc1_027_cell005.1, root088_m3_q2F_arc1_027_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
