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

/-- Breakpoints of cells 210..215 of piece `arc2` (q = 2). -/
def q2F_arc2_035_b : List QF := [
  (105, 128), (211, 256), (53, 64), (213, 256),
  (107, 128), (215, 256), (27, 32)]

private theorem root088_m3_q2F_arc2_035_cell000 :
    qlt (105, 128) (211, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (105, 128) (211, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_035_cell001 :
    qlt (211, 256) (53, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (211, 256) (53, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_035_cell002 :
    qlt (53, 64) (213, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (53, 64) (213, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_035_cell003 :
    qlt (213, 256) (107, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (213, 256) (107, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_035_cell004 :
    qlt (107, 128) (215, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (107, 128) (215, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_035_cell005 :
    qlt (215, 256) (27, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (215, 256) (27, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_035 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_035_b = true := by
  simp only [q2F_arc2_035_b, cellsOK, root088_m3_q2F_arc2_035_cell000.1, root088_m3_q2F_arc2_035_cell000.2, root088_m3_q2F_arc2_035_cell001.1, root088_m3_q2F_arc2_035_cell001.2, root088_m3_q2F_arc2_035_cell002.1, root088_m3_q2F_arc2_035_cell002.2, root088_m3_q2F_arc2_035_cell003.1, root088_m3_q2F_arc2_035_cell003.2, root088_m3_q2F_arc2_035_cell004.1, root088_m3_q2F_arc2_035_cell004.2, root088_m3_q2F_arc2_035_cell005.1, root088_m3_q2F_arc2_035_cell005.2, Bool.true_and]

/-- Breakpoints of cells 216..221 of piece `arc2` (q = 2). -/
def q2F_arc2_036_b : List QF := [
  (27, 32), (217, 256), (109, 128), (219, 256),
  (55, 64), (221, 256), (111, 128)]

private theorem root088_m3_q2F_arc2_036_cell000 :
    qlt (27, 32) (217, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (27, 32) (217, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_036_cell001 :
    qlt (217, 256) (109, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (217, 256) (109, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_036_cell002 :
    qlt (109, 128) (219, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (109, 128) (219, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_036_cell003 :
    qlt (219, 256) (55, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (219, 256) (55, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_036_cell004 :
    qlt (55, 64) (221, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (55, 64) (221, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_036_cell005 :
    qlt (221, 256) (111, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (221, 256) (111, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_036 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_036_b = true := by
  simp only [q2F_arc2_036_b, cellsOK, root088_m3_q2F_arc2_036_cell000.1, root088_m3_q2F_arc2_036_cell000.2, root088_m3_q2F_arc2_036_cell001.1, root088_m3_q2F_arc2_036_cell001.2, root088_m3_q2F_arc2_036_cell002.1, root088_m3_q2F_arc2_036_cell002.2, root088_m3_q2F_arc2_036_cell003.1, root088_m3_q2F_arc2_036_cell003.2, root088_m3_q2F_arc2_036_cell004.1, root088_m3_q2F_arc2_036_cell004.2, root088_m3_q2F_arc2_036_cell005.1, root088_m3_q2F_arc2_036_cell005.2, Bool.true_and]

/-- Breakpoints of cells 222..227 of piece `arc2` (q = 2). -/
def q2F_arc2_037_b : List QF := [
  (111, 128), (223, 256), (7, 8), (225, 256),
  (113, 128), (227, 256), (57, 64)]

private theorem root088_m3_q2F_arc2_037_cell000 :
    qlt (111, 128) (223, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (111, 128) (223, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_037_cell001 :
    qlt (223, 256) (7, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (223, 256) (7, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_037_cell002 :
    qlt (7, 8) (225, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (7, 8) (225, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_037_cell003 :
    qlt (225, 256) (113, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (225, 256) (113, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_037_cell004 :
    qlt (113, 128) (227, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (113, 128) (227, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_037_cell005 :
    qlt (227, 256) (57, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (227, 256) (57, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_037 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_037_b = true := by
  simp only [q2F_arc2_037_b, cellsOK, root088_m3_q2F_arc2_037_cell000.1, root088_m3_q2F_arc2_037_cell000.2, root088_m3_q2F_arc2_037_cell001.1, root088_m3_q2F_arc2_037_cell001.2, root088_m3_q2F_arc2_037_cell002.1, root088_m3_q2F_arc2_037_cell002.2, root088_m3_q2F_arc2_037_cell003.1, root088_m3_q2F_arc2_037_cell003.2, root088_m3_q2F_arc2_037_cell004.1, root088_m3_q2F_arc2_037_cell004.2, root088_m3_q2F_arc2_037_cell005.1, root088_m3_q2F_arc2_037_cell005.2, Bool.true_and]

/-- Breakpoints of cells 228..233 of piece `arc2` (q = 2). -/
def q2F_arc2_038_b : List QF := [
  (57, 64), (229, 256), (115, 128), (231, 256),
  (29, 32), (233, 256), (117, 128)]

private theorem root088_m3_q2F_arc2_038_cell000 :
    qlt (57, 64) (229, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (57, 64) (229, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_038_cell001 :
    qlt (229, 256) (115, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (229, 256) (115, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_038_cell002 :
    qlt (115, 128) (231, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (115, 128) (231, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_038_cell003 :
    qlt (231, 256) (29, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (231, 256) (29, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_038_cell004 :
    qlt (29, 32) (233, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (29, 32) (233, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_038_cell005 :
    qlt (233, 256) (117, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (233, 256) (117, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_038 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_038_b = true := by
  simp only [q2F_arc2_038_b, cellsOK, root088_m3_q2F_arc2_038_cell000.1, root088_m3_q2F_arc2_038_cell000.2, root088_m3_q2F_arc2_038_cell001.1, root088_m3_q2F_arc2_038_cell001.2, root088_m3_q2F_arc2_038_cell002.1, root088_m3_q2F_arc2_038_cell002.2, root088_m3_q2F_arc2_038_cell003.1, root088_m3_q2F_arc2_038_cell003.2, root088_m3_q2F_arc2_038_cell004.1, root088_m3_q2F_arc2_038_cell004.2, root088_m3_q2F_arc2_038_cell005.1, root088_m3_q2F_arc2_038_cell005.2, Bool.true_and]

/-- Breakpoints of cells 234..239 of piece `arc2` (q = 2). -/
def q2F_arc2_039_b : List QF := [
  (117, 128), (235, 256), (59, 64), (237, 256),
  (119, 128), (239, 256), (15, 16)]

private theorem root088_m3_q2F_arc2_039_cell000 :
    qlt (117, 128) (235, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (117, 128) (235, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_039_cell001 :
    qlt (235, 256) (59, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (235, 256) (59, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_039_cell002 :
    qlt (59, 64) (237, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (59, 64) (237, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_039_cell003 :
    qlt (237, 256) (119, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (237, 256) (119, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_039_cell004 :
    qlt (119, 128) (239, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (119, 128) (239, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_039_cell005 :
    qlt (239, 256) (15, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (239, 256) (15, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_039 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_039_b = true := by
  simp only [q2F_arc2_039_b, cellsOK, root088_m3_q2F_arc2_039_cell000.1, root088_m3_q2F_arc2_039_cell000.2, root088_m3_q2F_arc2_039_cell001.1, root088_m3_q2F_arc2_039_cell001.2, root088_m3_q2F_arc2_039_cell002.1, root088_m3_q2F_arc2_039_cell002.2, root088_m3_q2F_arc2_039_cell003.1, root088_m3_q2F_arc2_039_cell003.2, root088_m3_q2F_arc2_039_cell004.1, root088_m3_q2F_arc2_039_cell004.2, root088_m3_q2F_arc2_039_cell005.1, root088_m3_q2F_arc2_039_cell005.2, Bool.true_and]

/-- Breakpoints of cells 240..245 of piece `arc2` (q = 2). -/
def q2F_arc2_040_b : List QF := [
  (15, 16), (241, 256), (121, 128), (243, 256),
  (61, 64), (245, 256), (123, 128)]

private theorem root088_m3_q2F_arc2_040_cell000 :
    qlt (15, 16) (241, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (15, 16) (241, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_040_cell001 :
    qlt (241, 256) (121, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (241, 256) (121, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_040_cell002 :
    qlt (121, 128) (243, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (121, 128) (243, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_040_cell003 :
    qlt (243, 256) (61, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (243, 256) (61, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_040_cell004 :
    qlt (61, 64) (245, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (61, 64) (245, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_040_cell005 :
    qlt (245, 256) (123, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (245, 256) (123, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_040 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_040_b = true := by
  simp only [q2F_arc2_040_b, cellsOK, root088_m3_q2F_arc2_040_cell000.1, root088_m3_q2F_arc2_040_cell000.2, root088_m3_q2F_arc2_040_cell001.1, root088_m3_q2F_arc2_040_cell001.2, root088_m3_q2F_arc2_040_cell002.1, root088_m3_q2F_arc2_040_cell002.2, root088_m3_q2F_arc2_040_cell003.1, root088_m3_q2F_arc2_040_cell003.2, root088_m3_q2F_arc2_040_cell004.1, root088_m3_q2F_arc2_040_cell004.2, root088_m3_q2F_arc2_040_cell005.1, root088_m3_q2F_arc2_040_cell005.2, Bool.true_and]

/-- Breakpoints of cells 246..251 of piece `arc2` (q = 2). -/
def q2F_arc2_041_b : List QF := [
  (123, 128), (247, 256), (31, 32), (249, 256),
  (125, 128), (251, 256), (63, 64)]

private theorem root088_m3_q2F_arc2_041_cell000 :
    qlt (123, 128) (247, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (123, 128) (247, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_041_cell001 :
    qlt (247, 256) (31, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (247, 256) (31, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_041_cell002 :
    qlt (31, 32) (249, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (31, 32) (249, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_041_cell003 :
    qlt (249, 256) (125, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (249, 256) (125, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_041_cell004 :
    qlt (125, 128) (251, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (125, 128) (251, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_041_cell005 :
    qlt (251, 256) (63, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (251, 256) (63, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 2238 transcendental evaluations (field mode). -/
theorem q2F_arc2_041 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_041_b = true := by
  simp only [q2F_arc2_041_b, cellsOK, root088_m3_q2F_arc2_041_cell000.1, root088_m3_q2F_arc2_041_cell000.2, root088_m3_q2F_arc2_041_cell001.1, root088_m3_q2F_arc2_041_cell001.2, root088_m3_q2F_arc2_041_cell002.1, root088_m3_q2F_arc2_041_cell002.2, root088_m3_q2F_arc2_041_cell003.1, root088_m3_q2F_arc2_041_cell003.2, root088_m3_q2F_arc2_041_cell004.1, root088_m3_q2F_arc2_041_cell004.2, root088_m3_q2F_arc2_041_cell005.1, root088_m3_q2F_arc2_041_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
