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

/-- Breakpoints of cells 84..89 of piece `arc2` (q = 2). -/
def q2F_arc2_014_b : List QF := [
  (21, 64), (85, 256), (43, 128), (87, 256),
  (11, 32), (89, 256), (45, 128)]

private theorem root088_m3_q2F_arc2_014_cell000 :
    qlt (21, 64) (85, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (21, 64) (85, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_014_cell001 :
    qlt (85, 256) (43, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (85, 256) (43, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_014_cell002 :
    qlt (43, 128) (87, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (43, 128) (87, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_014_cell003 :
    qlt (87, 256) (11, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (87, 256) (11, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_014_cell004 :
    qlt (11, 32) (89, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (11, 32) (89, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_014_cell005 :
    qlt (89, 256) (45, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (89, 256) (45, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_014 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_014_b = true := by
  simp only [q2F_arc2_014_b, cellsOK, root088_m3_q2F_arc2_014_cell000.1, root088_m3_q2F_arc2_014_cell000.2, root088_m3_q2F_arc2_014_cell001.1, root088_m3_q2F_arc2_014_cell001.2, root088_m3_q2F_arc2_014_cell002.1, root088_m3_q2F_arc2_014_cell002.2, root088_m3_q2F_arc2_014_cell003.1, root088_m3_q2F_arc2_014_cell003.2, root088_m3_q2F_arc2_014_cell004.1, root088_m3_q2F_arc2_014_cell004.2, root088_m3_q2F_arc2_014_cell005.1, root088_m3_q2F_arc2_014_cell005.2, Bool.true_and]

/-- Breakpoints of cells 90..95 of piece `arc2` (q = 2). -/
def q2F_arc2_015_b : List QF := [
  (45, 128), (91, 256), (23, 64), (93, 256),
  (47, 128), (95, 256), (3, 8)]

private theorem root088_m3_q2F_arc2_015_cell000 :
    qlt (45, 128) (91, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (45, 128) (91, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_015_cell001 :
    qlt (91, 256) (23, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (91, 256) (23, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_015_cell002 :
    qlt (23, 64) (93, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (23, 64) (93, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_015_cell003 :
    qlt (93, 256) (47, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (93, 256) (47, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_015_cell004 :
    qlt (47, 128) (95, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (47, 128) (95, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_015_cell005 :
    qlt (95, 256) (3, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (95, 256) (3, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_015 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_015_b = true := by
  simp only [q2F_arc2_015_b, cellsOK, root088_m3_q2F_arc2_015_cell000.1, root088_m3_q2F_arc2_015_cell000.2, root088_m3_q2F_arc2_015_cell001.1, root088_m3_q2F_arc2_015_cell001.2, root088_m3_q2F_arc2_015_cell002.1, root088_m3_q2F_arc2_015_cell002.2, root088_m3_q2F_arc2_015_cell003.1, root088_m3_q2F_arc2_015_cell003.2, root088_m3_q2F_arc2_015_cell004.1, root088_m3_q2F_arc2_015_cell004.2, root088_m3_q2F_arc2_015_cell005.1, root088_m3_q2F_arc2_015_cell005.2, Bool.true_and]

/-- Breakpoints of cells 96..101 of piece `arc2` (q = 2). -/
def q2F_arc2_016_b : List QF := [
  (3, 8), (97, 256), (49, 128), (99, 256),
  (25, 64), (101, 256), (51, 128)]

private theorem root088_m3_q2F_arc2_016_cell000 :
    qlt (3, 8) (97, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (3, 8) (97, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_016_cell001 :
    qlt (97, 256) (49, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (97, 256) (49, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_016_cell002 :
    qlt (49, 128) (99, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (49, 128) (99, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_016_cell003 :
    qlt (99, 256) (25, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (99, 256) (25, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_016_cell004 :
    qlt (25, 64) (101, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (25, 64) (101, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_016_cell005 :
    qlt (101, 256) (51, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (101, 256) (51, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_016 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_016_b = true := by
  simp only [q2F_arc2_016_b, cellsOK, root088_m3_q2F_arc2_016_cell000.1, root088_m3_q2F_arc2_016_cell000.2, root088_m3_q2F_arc2_016_cell001.1, root088_m3_q2F_arc2_016_cell001.2, root088_m3_q2F_arc2_016_cell002.1, root088_m3_q2F_arc2_016_cell002.2, root088_m3_q2F_arc2_016_cell003.1, root088_m3_q2F_arc2_016_cell003.2, root088_m3_q2F_arc2_016_cell004.1, root088_m3_q2F_arc2_016_cell004.2, root088_m3_q2F_arc2_016_cell005.1, root088_m3_q2F_arc2_016_cell005.2, Bool.true_and]

/-- Breakpoints of cells 102..107 of piece `arc2` (q = 2). -/
def q2F_arc2_017_b : List QF := [
  (51, 128), (103, 256), (13, 32), (105, 256),
  (53, 128), (107, 256), (27, 64)]

private theorem root088_m3_q2F_arc2_017_cell000 :
    qlt (51, 128) (103, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (51, 128) (103, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_017_cell001 :
    qlt (103, 256) (13, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (103, 256) (13, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_017_cell002 :
    qlt (13, 32) (105, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (13, 32) (105, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_017_cell003 :
    qlt (105, 256) (53, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (105, 256) (53, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_017_cell004 :
    qlt (53, 128) (107, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (53, 128) (107, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_017_cell005 :
    qlt (107, 256) (27, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (107, 256) (27, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_017 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_017_b = true := by
  simp only [q2F_arc2_017_b, cellsOK, root088_m3_q2F_arc2_017_cell000.1, root088_m3_q2F_arc2_017_cell000.2, root088_m3_q2F_arc2_017_cell001.1, root088_m3_q2F_arc2_017_cell001.2, root088_m3_q2F_arc2_017_cell002.1, root088_m3_q2F_arc2_017_cell002.2, root088_m3_q2F_arc2_017_cell003.1, root088_m3_q2F_arc2_017_cell003.2, root088_m3_q2F_arc2_017_cell004.1, root088_m3_q2F_arc2_017_cell004.2, root088_m3_q2F_arc2_017_cell005.1, root088_m3_q2F_arc2_017_cell005.2, Bool.true_and]

/-- Breakpoints of cells 108..113 of piece `arc2` (q = 2). -/
def q2F_arc2_018_b : List QF := [
  (27, 64), (109, 256), (55, 128), (111, 256),
  (7, 16), (113, 256), (57, 128)]

private theorem root088_m3_q2F_arc2_018_cell000 :
    qlt (27, 64) (109, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (27, 64) (109, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_018_cell001 :
    qlt (109, 256) (55, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (109, 256) (55, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_018_cell002 :
    qlt (55, 128) (111, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (55, 128) (111, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_018_cell003 :
    qlt (111, 256) (7, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (111, 256) (7, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_018_cell004 :
    qlt (7, 16) (113, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (7, 16) (113, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_018_cell005 :
    qlt (113, 256) (57, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (113, 256) (57, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_018 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_018_b = true := by
  simp only [q2F_arc2_018_b, cellsOK, root088_m3_q2F_arc2_018_cell000.1, root088_m3_q2F_arc2_018_cell000.2, root088_m3_q2F_arc2_018_cell001.1, root088_m3_q2F_arc2_018_cell001.2, root088_m3_q2F_arc2_018_cell002.1, root088_m3_q2F_arc2_018_cell002.2, root088_m3_q2F_arc2_018_cell003.1, root088_m3_q2F_arc2_018_cell003.2, root088_m3_q2F_arc2_018_cell004.1, root088_m3_q2F_arc2_018_cell004.2, root088_m3_q2F_arc2_018_cell005.1, root088_m3_q2F_arc2_018_cell005.2, Bool.true_and]

/-- Breakpoints of cells 114..119 of piece `arc2` (q = 2). -/
def q2F_arc2_019_b : List QF := [
  (57, 128), (115, 256), (29, 64), (117, 256),
  (59, 128), (119, 256), (15, 32)]

private theorem root088_m3_q2F_arc2_019_cell000 :
    qlt (57, 128) (115, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (57, 128) (115, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_019_cell001 :
    qlt (115, 256) (29, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (115, 256) (29, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_019_cell002 :
    qlt (29, 64) (117, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (29, 64) (117, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_019_cell003 :
    qlt (117, 256) (59, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (117, 256) (59, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_019_cell004 :
    qlt (59, 128) (119, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (59, 128) (119, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_019_cell005 :
    qlt (119, 256) (15, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (119, 256) (15, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_019 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_019_b = true := by
  simp only [q2F_arc2_019_b, cellsOK, root088_m3_q2F_arc2_019_cell000.1, root088_m3_q2F_arc2_019_cell000.2, root088_m3_q2F_arc2_019_cell001.1, root088_m3_q2F_arc2_019_cell001.2, root088_m3_q2F_arc2_019_cell002.1, root088_m3_q2F_arc2_019_cell002.2, root088_m3_q2F_arc2_019_cell003.1, root088_m3_q2F_arc2_019_cell003.2, root088_m3_q2F_arc2_019_cell004.1, root088_m3_q2F_arc2_019_cell004.2, root088_m3_q2F_arc2_019_cell005.1, root088_m3_q2F_arc2_019_cell005.2, Bool.true_and]

/-- Breakpoints of cells 120..125 of piece `arc2` (q = 2). -/
def q2F_arc2_020_b : List QF := [
  (15, 32), (121, 256), (61, 128), (123, 256),
  (31, 64), (125, 256), (63, 128)]

private theorem root088_m3_q2F_arc2_020_cell000 :
    qlt (15, 32) (121, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (15, 32) (121, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_020_cell001 :
    qlt (121, 256) (61, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (121, 256) (61, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_020_cell002 :
    qlt (61, 128) (123, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (61, 128) (123, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_020_cell003 :
    qlt (123, 256) (31, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (123, 256) (31, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_020_cell004 :
    qlt (31, 64) (125, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (31, 64) (125, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_020_cell005 :
    qlt (125, 256) (63, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (125, 256) (63, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_020 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_020_b = true := by
  simp only [q2F_arc2_020_b, cellsOK, root088_m3_q2F_arc2_020_cell000.1, root088_m3_q2F_arc2_020_cell000.2, root088_m3_q2F_arc2_020_cell001.1, root088_m3_q2F_arc2_020_cell001.2, root088_m3_q2F_arc2_020_cell002.1, root088_m3_q2F_arc2_020_cell002.2, root088_m3_q2F_arc2_020_cell003.1, root088_m3_q2F_arc2_020_cell003.2, root088_m3_q2F_arc2_020_cell004.1, root088_m3_q2F_arc2_020_cell004.2, root088_m3_q2F_arc2_020_cell005.1, root088_m3_q2F_arc2_020_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
