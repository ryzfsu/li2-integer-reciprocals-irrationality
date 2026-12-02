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

/-- Breakpoints of cells 84..89 of piece `arc1` (q = 4). -/
def q4F_arc1_014_b : List QF := [
  (183, 256), (23, 32), (185, 256), (93, 128),
  (187, 256), (47, 64), (189, 256)]

private theorem root088_m3_q4F_arc1_014_cell000 :
    qlt (183, 256) (23, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (183, 256) (23, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_014_cell001 :
    qlt (23, 32) (185, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (23, 32) (185, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_014_cell002 :
    qlt (185, 256) (93, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (185, 256) (93, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_014_cell003 :
    qlt (93, 128) (187, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (93, 128) (187, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_014_cell004 :
    qlt (187, 256) (47, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (187, 256) (47, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_014_cell005 :
    qlt (47, 64) (189, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (47, 64) (189, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_014 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_014_b = true := by
  simp only [q4F_arc1_014_b, cellsOK, root088_m3_q4F_arc1_014_cell000.1, root088_m3_q4F_arc1_014_cell000.2, root088_m3_q4F_arc1_014_cell001.1, root088_m3_q4F_arc1_014_cell001.2, root088_m3_q4F_arc1_014_cell002.1, root088_m3_q4F_arc1_014_cell002.2, root088_m3_q4F_arc1_014_cell003.1, root088_m3_q4F_arc1_014_cell003.2, root088_m3_q4F_arc1_014_cell004.1, root088_m3_q4F_arc1_014_cell004.2, root088_m3_q4F_arc1_014_cell005.1, root088_m3_q4F_arc1_014_cell005.2, Bool.true_and]

/-- Breakpoints of cells 90..95 of piece `arc1` (q = 4). -/
def q4F_arc1_015_b : List QF := [
  (189, 256), (95, 128), (191, 256), (3, 4),
  (193, 256), (97, 128), (195, 256)]

private theorem root088_m3_q4F_arc1_015_cell000 :
    qlt (189, 256) (95, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (189, 256) (95, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_015_cell001 :
    qlt (95, 128) (191, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (95, 128) (191, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_015_cell002 :
    qlt (191, 256) (3, 4) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (191, 256) (3, 4)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_015_cell003 :
    qlt (3, 4) (193, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (3, 4) (193, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_015_cell004 :
    qlt (193, 256) (97, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (193, 256) (97, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_015_cell005 :
    qlt (97, 128) (195, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (97, 128) (195, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_015 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_015_b = true := by
  simp only [q4F_arc1_015_b, cellsOK, root088_m3_q4F_arc1_015_cell000.1, root088_m3_q4F_arc1_015_cell000.2, root088_m3_q4F_arc1_015_cell001.1, root088_m3_q4F_arc1_015_cell001.2, root088_m3_q4F_arc1_015_cell002.1, root088_m3_q4F_arc1_015_cell002.2, root088_m3_q4F_arc1_015_cell003.1, root088_m3_q4F_arc1_015_cell003.2, root088_m3_q4F_arc1_015_cell004.1, root088_m3_q4F_arc1_015_cell004.2, root088_m3_q4F_arc1_015_cell005.1, root088_m3_q4F_arc1_015_cell005.2, Bool.true_and]

/-- Breakpoints of cells 96..101 of piece `arc1` (q = 4). -/
def q4F_arc1_016_b : List QF := [
  (195, 256), (49, 64), (197, 256), (99, 128),
  (199, 256), (25, 32), (201, 256)]

private theorem root088_m3_q4F_arc1_016_cell000 :
    qlt (195, 256) (49, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (195, 256) (49, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_016_cell001 :
    qlt (49, 64) (197, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (49, 64) (197, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_016_cell002 :
    qlt (197, 256) (99, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (197, 256) (99, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_016_cell003 :
    qlt (99, 128) (199, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (99, 128) (199, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_016_cell004 :
    qlt (199, 256) (25, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (199, 256) (25, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_016_cell005 :
    qlt (25, 32) (201, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (25, 32) (201, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_016 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_016_b = true := by
  simp only [q4F_arc1_016_b, cellsOK, root088_m3_q4F_arc1_016_cell000.1, root088_m3_q4F_arc1_016_cell000.2, root088_m3_q4F_arc1_016_cell001.1, root088_m3_q4F_arc1_016_cell001.2, root088_m3_q4F_arc1_016_cell002.1, root088_m3_q4F_arc1_016_cell002.2, root088_m3_q4F_arc1_016_cell003.1, root088_m3_q4F_arc1_016_cell003.2, root088_m3_q4F_arc1_016_cell004.1, root088_m3_q4F_arc1_016_cell004.2, root088_m3_q4F_arc1_016_cell005.1, root088_m3_q4F_arc1_016_cell005.2, Bool.true_and]

/-- Breakpoints of cells 102..107 of piece `arc1` (q = 4). -/
def q4F_arc1_017_b : List QF := [
  (201, 256), (101, 128), (203, 256), (51, 64),
  (205, 256), (103, 128), (207, 256)]

private theorem root088_m3_q4F_arc1_017_cell000 :
    qlt (201, 256) (101, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (201, 256) (101, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_017_cell001 :
    qlt (101, 128) (203, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (101, 128) (203, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_017_cell002 :
    qlt (203, 256) (51, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (203, 256) (51, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_017_cell003 :
    qlt (51, 64) (205, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (51, 64) (205, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_017_cell004 :
    qlt (205, 256) (103, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (205, 256) (103, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_017_cell005 :
    qlt (103, 128) (207, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (103, 128) (207, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_017 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_017_b = true := by
  simp only [q4F_arc1_017_b, cellsOK, root088_m3_q4F_arc1_017_cell000.1, root088_m3_q4F_arc1_017_cell000.2, root088_m3_q4F_arc1_017_cell001.1, root088_m3_q4F_arc1_017_cell001.2, root088_m3_q4F_arc1_017_cell002.1, root088_m3_q4F_arc1_017_cell002.2, root088_m3_q4F_arc1_017_cell003.1, root088_m3_q4F_arc1_017_cell003.2, root088_m3_q4F_arc1_017_cell004.1, root088_m3_q4F_arc1_017_cell004.2, root088_m3_q4F_arc1_017_cell005.1, root088_m3_q4F_arc1_017_cell005.2, Bool.true_and]

/-- Breakpoints of cells 108..113 of piece `arc1` (q = 4). -/
def q4F_arc1_018_b : List QF := [
  (207, 256), (13, 16), (209, 256), (105, 128),
  (211, 256), (53, 64), (213, 256)]

private theorem root088_m3_q4F_arc1_018_cell000 :
    qlt (207, 256) (13, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (207, 256) (13, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_018_cell001 :
    qlt (13, 16) (209, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (13, 16) (209, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_018_cell002 :
    qlt (209, 256) (105, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (209, 256) (105, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_018_cell003 :
    qlt (105, 128) (211, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (105, 128) (211, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_018_cell004 :
    qlt (211, 256) (53, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (211, 256) (53, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_018_cell005 :
    qlt (53, 64) (213, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (53, 64) (213, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_018 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_018_b = true := by
  simp only [q4F_arc1_018_b, cellsOK, root088_m3_q4F_arc1_018_cell000.1, root088_m3_q4F_arc1_018_cell000.2, root088_m3_q4F_arc1_018_cell001.1, root088_m3_q4F_arc1_018_cell001.2, root088_m3_q4F_arc1_018_cell002.1, root088_m3_q4F_arc1_018_cell002.2, root088_m3_q4F_arc1_018_cell003.1, root088_m3_q4F_arc1_018_cell003.2, root088_m3_q4F_arc1_018_cell004.1, root088_m3_q4F_arc1_018_cell004.2, root088_m3_q4F_arc1_018_cell005.1, root088_m3_q4F_arc1_018_cell005.2, Bool.true_and]

/-- Breakpoints of cells 114..119 of piece `arc1` (q = 4). -/
def q4F_arc1_019_b : List QF := [
  (213, 256), (107, 128), (215, 256), (27, 32),
  (109, 128), (219, 256), (55, 64)]

private theorem root088_m3_q4F_arc1_019_cell000 :
    qlt (213, 256) (107, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (213, 256) (107, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_019_cell001 :
    qlt (107, 128) (215, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (107, 128) (215, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_019_cell002 :
    qlt (215, 256) (27, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (215, 256) (27, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_019_cell003 :
    qlt (27, 32) (109, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (27, 32) (109, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_019_cell004 :
    qlt (109, 128) (219, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (109, 128) (219, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_019_cell005 :
    qlt (219, 256) (55, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (219, 256) (55, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_019 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_019_b = true := by
  simp only [q4F_arc1_019_b, cellsOK, root088_m3_q4F_arc1_019_cell000.1, root088_m3_q4F_arc1_019_cell000.2, root088_m3_q4F_arc1_019_cell001.1, root088_m3_q4F_arc1_019_cell001.2, root088_m3_q4F_arc1_019_cell002.1, root088_m3_q4F_arc1_019_cell002.2, root088_m3_q4F_arc1_019_cell003.1, root088_m3_q4F_arc1_019_cell003.2, root088_m3_q4F_arc1_019_cell004.1, root088_m3_q4F_arc1_019_cell004.2, root088_m3_q4F_arc1_019_cell005.1, root088_m3_q4F_arc1_019_cell005.2, Bool.true_and]

/-- Breakpoints of cells 120..125 of piece `arc1` (q = 4). -/
def q4F_arc1_020_b : List QF := [
  (55, 64), (221, 256), (111, 128), (223, 256),
  (7, 8), (113, 128), (227, 256)]

private theorem root088_m3_q4F_arc1_020_cell000 :
    qlt (55, 64) (221, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (55, 64) (221, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_020_cell001 :
    qlt (221, 256) (111, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (221, 256) (111, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_020_cell002 :
    qlt (111, 128) (223, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (111, 128) (223, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_020_cell003 :
    qlt (223, 256) (7, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (223, 256) (7, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_020_cell004 :
    qlt (7, 8) (113, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (7, 8) (113, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_arc1_020_cell005 :
    qlt (113, 128) (227, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .arc1) (113, 128) (227, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2190 transcendental evaluations (field mode). -/
theorem q4F_arc1_020 :
    cellsOK (fieldUB q4D 4 vLogRF .arc1) (kzQ 4) q4F_arc1_020_b = true := by
  simp only [q4F_arc1_020_b, cellsOK, root088_m3_q4F_arc1_020_cell000.1, root088_m3_q4F_arc1_020_cell000.2, root088_m3_q4F_arc1_020_cell001.1, root088_m3_q4F_arc1_020_cell001.2, root088_m3_q4F_arc1_020_cell002.1, root088_m3_q4F_arc1_020_cell002.2, root088_m3_q4F_arc1_020_cell003.1, root088_m3_q4F_arc1_020_cell003.2, root088_m3_q4F_arc1_020_cell004.1, root088_m3_q4F_arc1_020_cell004.2, root088_m3_q4F_arc1_020_cell005.1, root088_m3_q4F_arc1_020_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
