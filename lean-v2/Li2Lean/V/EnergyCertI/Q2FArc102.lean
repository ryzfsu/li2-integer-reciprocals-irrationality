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

/-- Breakpoints of cells 84..89 of piece `arc1` (q = 2). -/
def q2F_arc1_014_b : List QF := [
  (155, 256), (39, 64), (157, 256), (79, 128),
  (159, 256), (5, 8), (161, 256)]

private theorem root088_m3_q2F_arc1_014_cell000 :
    qlt (155, 256) (39, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (155, 256) (39, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_014_cell001 :
    qlt (39, 64) (157, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (39, 64) (157, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_014_cell002 :
    qlt (157, 256) (79, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (157, 256) (79, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_014_cell003 :
    qlt (79, 128) (159, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (79, 128) (159, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_014_cell004 :
    qlt (159, 256) (5, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (159, 256) (5, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_014_cell005 :
    qlt (5, 8) (161, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (5, 8) (161, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_014 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_014_b = true := by
  simp only [q2F_arc1_014_b, cellsOK, root088_m3_q2F_arc1_014_cell000.1, root088_m3_q2F_arc1_014_cell000.2, root088_m3_q2F_arc1_014_cell001.1, root088_m3_q2F_arc1_014_cell001.2, root088_m3_q2F_arc1_014_cell002.1, root088_m3_q2F_arc1_014_cell002.2, root088_m3_q2F_arc1_014_cell003.1, root088_m3_q2F_arc1_014_cell003.2, root088_m3_q2F_arc1_014_cell004.1, root088_m3_q2F_arc1_014_cell004.2, root088_m3_q2F_arc1_014_cell005.1, root088_m3_q2F_arc1_014_cell005.2, Bool.true_and]

/-- Breakpoints of cells 90..95 of piece `arc1` (q = 2). -/
def q2F_arc1_015_b : List QF := [
  (161, 256), (81, 128), (163, 256), (41, 64),
  (165, 256), (83, 128), (167, 256)]

private theorem root088_m3_q2F_arc1_015_cell000 :
    qlt (161, 256) (81, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (161, 256) (81, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_015_cell001 :
    qlt (81, 128) (163, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (81, 128) (163, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_015_cell002 :
    qlt (163, 256) (41, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (163, 256) (41, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_015_cell003 :
    qlt (41, 64) (165, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (41, 64) (165, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_015_cell004 :
    qlt (165, 256) (83, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (165, 256) (83, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_015_cell005 :
    qlt (83, 128) (167, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (83, 128) (167, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_015 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_015_b = true := by
  simp only [q2F_arc1_015_b, cellsOK, root088_m3_q2F_arc1_015_cell000.1, root088_m3_q2F_arc1_015_cell000.2, root088_m3_q2F_arc1_015_cell001.1, root088_m3_q2F_arc1_015_cell001.2, root088_m3_q2F_arc1_015_cell002.1, root088_m3_q2F_arc1_015_cell002.2, root088_m3_q2F_arc1_015_cell003.1, root088_m3_q2F_arc1_015_cell003.2, root088_m3_q2F_arc1_015_cell004.1, root088_m3_q2F_arc1_015_cell004.2, root088_m3_q2F_arc1_015_cell005.1, root088_m3_q2F_arc1_015_cell005.2, Bool.true_and]

/-- Breakpoints of cells 96..101 of piece `arc1` (q = 2). -/
def q2F_arc1_016_b : List QF := [
  (167, 256), (21, 32), (169, 256), (85, 128),
  (171, 256), (43, 64), (173, 256)]

private theorem root088_m3_q2F_arc1_016_cell000 :
    qlt (167, 256) (21, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (167, 256) (21, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_016_cell001 :
    qlt (21, 32) (169, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (21, 32) (169, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_016_cell002 :
    qlt (169, 256) (85, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (169, 256) (85, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_016_cell003 :
    qlt (85, 128) (171, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (85, 128) (171, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_016_cell004 :
    qlt (171, 256) (43, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (171, 256) (43, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_016_cell005 :
    qlt (43, 64) (173, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (43, 64) (173, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_016 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_016_b = true := by
  simp only [q2F_arc1_016_b, cellsOK, root088_m3_q2F_arc1_016_cell000.1, root088_m3_q2F_arc1_016_cell000.2, root088_m3_q2F_arc1_016_cell001.1, root088_m3_q2F_arc1_016_cell001.2, root088_m3_q2F_arc1_016_cell002.1, root088_m3_q2F_arc1_016_cell002.2, root088_m3_q2F_arc1_016_cell003.1, root088_m3_q2F_arc1_016_cell003.2, root088_m3_q2F_arc1_016_cell004.1, root088_m3_q2F_arc1_016_cell004.2, root088_m3_q2F_arc1_016_cell005.1, root088_m3_q2F_arc1_016_cell005.2, Bool.true_and]

/-- Breakpoints of cells 102..107 of piece `arc1` (q = 2). -/
def q2F_arc1_017_b : List QF := [
  (173, 256), (87, 128), (175, 256), (11, 16),
  (177, 256), (89, 128), (179, 256)]

private theorem root088_m3_q2F_arc1_017_cell000 :
    qlt (173, 256) (87, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (173, 256) (87, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_017_cell001 :
    qlt (87, 128) (175, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (87, 128) (175, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_017_cell002 :
    qlt (175, 256) (11, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (175, 256) (11, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_017_cell003 :
    qlt (11, 16) (177, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (11, 16) (177, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_017_cell004 :
    qlt (177, 256) (89, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (177, 256) (89, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_017_cell005 :
    qlt (89, 128) (179, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (89, 128) (179, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_017 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_017_b = true := by
  simp only [q2F_arc1_017_b, cellsOK, root088_m3_q2F_arc1_017_cell000.1, root088_m3_q2F_arc1_017_cell000.2, root088_m3_q2F_arc1_017_cell001.1, root088_m3_q2F_arc1_017_cell001.2, root088_m3_q2F_arc1_017_cell002.1, root088_m3_q2F_arc1_017_cell002.2, root088_m3_q2F_arc1_017_cell003.1, root088_m3_q2F_arc1_017_cell003.2, root088_m3_q2F_arc1_017_cell004.1, root088_m3_q2F_arc1_017_cell004.2, root088_m3_q2F_arc1_017_cell005.1, root088_m3_q2F_arc1_017_cell005.2, Bool.true_and]

/-- Breakpoints of cells 108..113 of piece `arc1` (q = 2). -/
def q2F_arc1_018_b : List QF := [
  (179, 256), (45, 64), (181, 256), (91, 128),
  (183, 256), (23, 32), (185, 256)]

private theorem root088_m3_q2F_arc1_018_cell000 :
    qlt (179, 256) (45, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (179, 256) (45, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_018_cell001 :
    qlt (45, 64) (181, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (45, 64) (181, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_018_cell002 :
    qlt (181, 256) (91, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (181, 256) (91, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_018_cell003 :
    qlt (91, 128) (183, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (91, 128) (183, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_018_cell004 :
    qlt (183, 256) (23, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (183, 256) (23, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_018_cell005 :
    qlt (23, 32) (185, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (23, 32) (185, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_018 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_018_b = true := by
  simp only [q2F_arc1_018_b, cellsOK, root088_m3_q2F_arc1_018_cell000.1, root088_m3_q2F_arc1_018_cell000.2, root088_m3_q2F_arc1_018_cell001.1, root088_m3_q2F_arc1_018_cell001.2, root088_m3_q2F_arc1_018_cell002.1, root088_m3_q2F_arc1_018_cell002.2, root088_m3_q2F_arc1_018_cell003.1, root088_m3_q2F_arc1_018_cell003.2, root088_m3_q2F_arc1_018_cell004.1, root088_m3_q2F_arc1_018_cell004.2, root088_m3_q2F_arc1_018_cell005.1, root088_m3_q2F_arc1_018_cell005.2, Bool.true_and]

/-- Breakpoints of cells 114..119 of piece `arc1` (q = 2). -/
def q2F_arc1_019_b : List QF := [
  (185, 256), (93, 128), (187, 256), (47, 64),
  (189, 256), (95, 128), (191, 256)]

private theorem root088_m3_q2F_arc1_019_cell000 :
    qlt (185, 256) (93, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (185, 256) (93, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_019_cell001 :
    qlt (93, 128) (187, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (93, 128) (187, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_019_cell002 :
    qlt (187, 256) (47, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (187, 256) (47, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_019_cell003 :
    qlt (47, 64) (189, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (47, 64) (189, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_019_cell004 :
    qlt (189, 256) (95, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (189, 256) (95, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_019_cell005 :
    qlt (95, 128) (191, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (95, 128) (191, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_019 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_019_b = true := by
  simp only [q2F_arc1_019_b, cellsOK, root088_m3_q2F_arc1_019_cell000.1, root088_m3_q2F_arc1_019_cell000.2, root088_m3_q2F_arc1_019_cell001.1, root088_m3_q2F_arc1_019_cell001.2, root088_m3_q2F_arc1_019_cell002.1, root088_m3_q2F_arc1_019_cell002.2, root088_m3_q2F_arc1_019_cell003.1, root088_m3_q2F_arc1_019_cell003.2, root088_m3_q2F_arc1_019_cell004.1, root088_m3_q2F_arc1_019_cell004.2, root088_m3_q2F_arc1_019_cell005.1, root088_m3_q2F_arc1_019_cell005.2, Bool.true_and]

/-- Breakpoints of cells 120..125 of piece `arc1` (q = 2). -/
def q2F_arc1_020_b : List QF := [
  (191, 256), (3, 4), (193, 256), (97, 128),
  (195, 256), (49, 64), (197, 256)]

private theorem root088_m3_q2F_arc1_020_cell000 :
    qlt (191, 256) (3, 4) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (191, 256) (3, 4)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_020_cell001 :
    qlt (3, 4) (193, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (3, 4) (193, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_020_cell002 :
    qlt (193, 256) (97, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (193, 256) (97, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_020_cell003 :
    qlt (97, 128) (195, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (97, 128) (195, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_020_cell004 :
    qlt (195, 256) (49, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (195, 256) (49, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc1_020_cell005 :
    qlt (49, 64) (197, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc1) (49, 64) (197, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc1_020 :
    cellsOK (fieldUB q2D 2 vLogRF .arc1) (kzQ 2) q2F_arc1_020_b = true := by
  simp only [q2F_arc1_020_b, cellsOK, root088_m3_q2F_arc1_020_cell000.1, root088_m3_q2F_arc1_020_cell000.2, root088_m3_q2F_arc1_020_cell001.1, root088_m3_q2F_arc1_020_cell001.2, root088_m3_q2F_arc1_020_cell002.1, root088_m3_q2F_arc1_020_cell002.2, root088_m3_q2F_arc1_020_cell003.1, root088_m3_q2F_arc1_020_cell003.2, root088_m3_q2F_arc1_020_cell004.1, root088_m3_q2F_arc1_020_cell004.2, root088_m3_q2F_arc1_020_cell005.1, root088_m3_q2F_arc1_020_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
