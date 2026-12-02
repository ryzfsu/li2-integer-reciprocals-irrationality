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

/-- Breakpoints of cells 350..359 of piece `vhi` (q = 4). -/
def q4F_vhi_035_b : List QF := [
  (559, 640), (1119, 1280), (7, 8), (1121, 1280),
  (561, 640), (1123, 1280), (281, 320), (225, 256),
  (563, 640), (1127, 1280), (141, 160)]

private theorem root088_m3_q4F_vhi_035_cell000 :
    qlt (559, 640) (1119, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (559, 640) (1119, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell001 :
    qlt (1119, 1280) (7, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1119, 1280) (7, 8)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell002 :
    qlt (7, 8) (1121, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (7, 8) (1121, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell003 :
    qlt (1121, 1280) (561, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1121, 1280) (561, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell004 :
    qlt (561, 640) (1123, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (561, 640) (1123, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell005 :
    qlt (1123, 1280) (281, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1123, 1280) (281, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell006 :
    qlt (281, 320) (225, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (281, 320) (225, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell007 :
    qlt (225, 256) (563, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (225, 256) (563, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell008 :
    qlt (563, 640) (1127, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (563, 640) (1127, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_035_cell009 :
    qlt (1127, 1280) (141, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1127, 1280) (141, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_035 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_035_b = true := by
  simp only [q4F_vhi_035_b, cellsOK, root088_m3_q4F_vhi_035_cell000.1, root088_m3_q4F_vhi_035_cell000.2, root088_m3_q4F_vhi_035_cell001.1, root088_m3_q4F_vhi_035_cell001.2, root088_m3_q4F_vhi_035_cell002.1, root088_m3_q4F_vhi_035_cell002.2, root088_m3_q4F_vhi_035_cell003.1, root088_m3_q4F_vhi_035_cell003.2, root088_m3_q4F_vhi_035_cell004.1, root088_m3_q4F_vhi_035_cell004.2, root088_m3_q4F_vhi_035_cell005.1, root088_m3_q4F_vhi_035_cell005.2, root088_m3_q4F_vhi_035_cell006.1, root088_m3_q4F_vhi_035_cell006.2, root088_m3_q4F_vhi_035_cell007.1, root088_m3_q4F_vhi_035_cell007.2, root088_m3_q4F_vhi_035_cell008.1, root088_m3_q4F_vhi_035_cell008.2, root088_m3_q4F_vhi_035_cell009.1, root088_m3_q4F_vhi_035_cell009.2, Bool.true_and]

/-- Breakpoints of cells 360..369 of piece `vhi` (q = 4). -/
def q4F_vhi_036_b : List QF := [
  (141, 160), (1129, 1280), (113, 128), (1131, 1280),
  (283, 320), (1133, 1280), (567, 640), (227, 256),
  (71, 80), (1137, 1280), (569, 640)]

private theorem root088_m3_q4F_vhi_036_cell000 :
    qlt (141, 160) (1129, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (141, 160) (1129, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell001 :
    qlt (1129, 1280) (113, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1129, 1280) (113, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell002 :
    qlt (113, 128) (1131, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (113, 128) (1131, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell003 :
    qlt (1131, 1280) (283, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1131, 1280) (283, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell004 :
    qlt (283, 320) (1133, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (283, 320) (1133, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell005 :
    qlt (1133, 1280) (567, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1133, 1280) (567, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell006 :
    qlt (567, 640) (227, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (567, 640) (227, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell007 :
    qlt (227, 256) (71, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (227, 256) (71, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell008 :
    qlt (71, 80) (1137, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (71, 80) (1137, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_036_cell009 :
    qlt (1137, 1280) (569, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1137, 1280) (569, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_036 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_036_b = true := by
  simp only [q4F_vhi_036_b, cellsOK, root088_m3_q4F_vhi_036_cell000.1, root088_m3_q4F_vhi_036_cell000.2, root088_m3_q4F_vhi_036_cell001.1, root088_m3_q4F_vhi_036_cell001.2, root088_m3_q4F_vhi_036_cell002.1, root088_m3_q4F_vhi_036_cell002.2, root088_m3_q4F_vhi_036_cell003.1, root088_m3_q4F_vhi_036_cell003.2, root088_m3_q4F_vhi_036_cell004.1, root088_m3_q4F_vhi_036_cell004.2, root088_m3_q4F_vhi_036_cell005.1, root088_m3_q4F_vhi_036_cell005.2, root088_m3_q4F_vhi_036_cell006.1, root088_m3_q4F_vhi_036_cell006.2, root088_m3_q4F_vhi_036_cell007.1, root088_m3_q4F_vhi_036_cell007.2, root088_m3_q4F_vhi_036_cell008.1, root088_m3_q4F_vhi_036_cell008.2, root088_m3_q4F_vhi_036_cell009.1, root088_m3_q4F_vhi_036_cell009.2, Bool.true_and]

/-- Breakpoints of cells 370..379 of piece `vhi` (q = 4). -/
def q4F_vhi_037_b : List QF := [
  (569, 640), (1139, 1280), (57, 64), (1141, 1280),
  (571, 640), (1143, 1280), (143, 160), (229, 256),
  (573, 640), (1147, 1280), (287, 320)]

private theorem root088_m3_q4F_vhi_037_cell000 :
    qlt (569, 640) (1139, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (569, 640) (1139, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell001 :
    qlt (1139, 1280) (57, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1139, 1280) (57, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell002 :
    qlt (57, 64) (1141, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (57, 64) (1141, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell003 :
    qlt (1141, 1280) (571, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1141, 1280) (571, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell004 :
    qlt (571, 640) (1143, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (571, 640) (1143, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell005 :
    qlt (1143, 1280) (143, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1143, 1280) (143, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell006 :
    qlt (143, 160) (229, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (143, 160) (229, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell007 :
    qlt (229, 256) (573, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (229, 256) (573, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell008 :
    qlt (573, 640) (1147, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (573, 640) (1147, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_037_cell009 :
    qlt (1147, 1280) (287, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1147, 1280) (287, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_037 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_037_b = true := by
  simp only [q4F_vhi_037_b, cellsOK, root088_m3_q4F_vhi_037_cell000.1, root088_m3_q4F_vhi_037_cell000.2, root088_m3_q4F_vhi_037_cell001.1, root088_m3_q4F_vhi_037_cell001.2, root088_m3_q4F_vhi_037_cell002.1, root088_m3_q4F_vhi_037_cell002.2, root088_m3_q4F_vhi_037_cell003.1, root088_m3_q4F_vhi_037_cell003.2, root088_m3_q4F_vhi_037_cell004.1, root088_m3_q4F_vhi_037_cell004.2, root088_m3_q4F_vhi_037_cell005.1, root088_m3_q4F_vhi_037_cell005.2, root088_m3_q4F_vhi_037_cell006.1, root088_m3_q4F_vhi_037_cell006.2, root088_m3_q4F_vhi_037_cell007.1, root088_m3_q4F_vhi_037_cell007.2, root088_m3_q4F_vhi_037_cell008.1, root088_m3_q4F_vhi_037_cell008.2, root088_m3_q4F_vhi_037_cell009.1, root088_m3_q4F_vhi_037_cell009.2, Bool.true_and]

/-- Breakpoints of cells 380..389 of piece `vhi` (q = 4). -/
def q4F_vhi_038_b : List QF := [
  (287, 320), (1149, 1280), (115, 128), (1151, 1280),
  (9, 10), (1153, 1280), (577, 640), (231, 256),
  (289, 320), (1157, 1280), (579, 640)]

private theorem root088_m3_q4F_vhi_038_cell000 :
    qlt (287, 320) (1149, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (287, 320) (1149, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell001 :
    qlt (1149, 1280) (115, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1149, 1280) (115, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell002 :
    qlt (115, 128) (1151, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (115, 128) (1151, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell003 :
    qlt (1151, 1280) (9, 10) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1151, 1280) (9, 10)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell004 :
    qlt (9, 10) (1153, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (9, 10) (1153, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell005 :
    qlt (1153, 1280) (577, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1153, 1280) (577, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell006 :
    qlt (577, 640) (231, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (577, 640) (231, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell007 :
    qlt (231, 256) (289, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (231, 256) (289, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell008 :
    qlt (289, 320) (1157, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (289, 320) (1157, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_038_cell009 :
    qlt (1157, 1280) (579, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1157, 1280) (579, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_038 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_038_b = true := by
  simp only [q4F_vhi_038_b, cellsOK, root088_m3_q4F_vhi_038_cell000.1, root088_m3_q4F_vhi_038_cell000.2, root088_m3_q4F_vhi_038_cell001.1, root088_m3_q4F_vhi_038_cell001.2, root088_m3_q4F_vhi_038_cell002.1, root088_m3_q4F_vhi_038_cell002.2, root088_m3_q4F_vhi_038_cell003.1, root088_m3_q4F_vhi_038_cell003.2, root088_m3_q4F_vhi_038_cell004.1, root088_m3_q4F_vhi_038_cell004.2, root088_m3_q4F_vhi_038_cell005.1, root088_m3_q4F_vhi_038_cell005.2, root088_m3_q4F_vhi_038_cell006.1, root088_m3_q4F_vhi_038_cell006.2, root088_m3_q4F_vhi_038_cell007.1, root088_m3_q4F_vhi_038_cell007.2, root088_m3_q4F_vhi_038_cell008.1, root088_m3_q4F_vhi_038_cell008.2, root088_m3_q4F_vhi_038_cell009.1, root088_m3_q4F_vhi_038_cell009.2, Bool.true_and]

/-- Breakpoints of cells 390..399 of piece `vhi` (q = 4). -/
def q4F_vhi_039_b : List QF := [
  (579, 640), (1159, 1280), (29, 32), (1161, 1280),
  (581, 640), (465, 512), (1163, 1280), (2327, 2560),
  (291, 320), (2329, 2560), (233, 256)]

private theorem root088_m3_q4F_vhi_039_cell000 :
    qlt (579, 640) (1159, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (579, 640) (1159, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell001 :
    qlt (1159, 1280) (29, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1159, 1280) (29, 32)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell002 :
    qlt (29, 32) (1161, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (29, 32) (1161, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell003 :
    qlt (1161, 1280) (581, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1161, 1280) (581, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell004 :
    qlt (581, 640) (465, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (581, 640) (465, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell005 :
    qlt (465, 512) (1163, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (465, 512) (1163, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell006 :
    qlt (1163, 1280) (2327, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1163, 1280) (2327, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell007 :
    qlt (2327, 2560) (291, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2327, 2560) (291, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell008 :
    qlt (291, 320) (2329, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (291, 320) (2329, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_039_cell009 :
    qlt (2329, 2560) (233, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2329, 2560) (233, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_039 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_039_b = true := by
  simp only [q4F_vhi_039_b, cellsOK, root088_m3_q4F_vhi_039_cell000.1, root088_m3_q4F_vhi_039_cell000.2, root088_m3_q4F_vhi_039_cell001.1, root088_m3_q4F_vhi_039_cell001.2, root088_m3_q4F_vhi_039_cell002.1, root088_m3_q4F_vhi_039_cell002.2, root088_m3_q4F_vhi_039_cell003.1, root088_m3_q4F_vhi_039_cell003.2, root088_m3_q4F_vhi_039_cell004.1, root088_m3_q4F_vhi_039_cell004.2, root088_m3_q4F_vhi_039_cell005.1, root088_m3_q4F_vhi_039_cell005.2, root088_m3_q4F_vhi_039_cell006.1, root088_m3_q4F_vhi_039_cell006.2, root088_m3_q4F_vhi_039_cell007.1, root088_m3_q4F_vhi_039_cell007.2, root088_m3_q4F_vhi_039_cell008.1, root088_m3_q4F_vhi_039_cell008.2, root088_m3_q4F_vhi_039_cell009.1, root088_m3_q4F_vhi_039_cell009.2, Bool.true_and]

/-- Breakpoints of cells 400..409 of piece `vhi` (q = 4). -/
def q4F_vhi_040_b : List QF := [
  (233, 256), (2331, 2560), (583, 640), (2333, 2560),
  (1167, 1280), (467, 512), (73, 80), (2337, 2560),
  (1169, 1280), (2339, 2560), (117, 128)]

private theorem root088_m3_q4F_vhi_040_cell000 :
    qlt (233, 256) (2331, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (233, 256) (2331, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell001 :
    qlt (2331, 2560) (583, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2331, 2560) (583, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell002 :
    qlt (583, 640) (2333, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (583, 640) (2333, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell003 :
    qlt (2333, 2560) (1167, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2333, 2560) (1167, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell004 :
    qlt (1167, 1280) (467, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1167, 1280) (467, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell005 :
    qlt (467, 512) (73, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (467, 512) (73, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell006 :
    qlt (73, 80) (2337, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (73, 80) (2337, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell007 :
    qlt (2337, 2560) (1169, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2337, 2560) (1169, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell008 :
    qlt (1169, 1280) (2339, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1169, 1280) (2339, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_040_cell009 :
    qlt (2339, 2560) (117, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2339, 2560) (117, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_040 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_040_b = true := by
  simp only [q4F_vhi_040_b, cellsOK, root088_m3_q4F_vhi_040_cell000.1, root088_m3_q4F_vhi_040_cell000.2, root088_m3_q4F_vhi_040_cell001.1, root088_m3_q4F_vhi_040_cell001.2, root088_m3_q4F_vhi_040_cell002.1, root088_m3_q4F_vhi_040_cell002.2, root088_m3_q4F_vhi_040_cell003.1, root088_m3_q4F_vhi_040_cell003.2, root088_m3_q4F_vhi_040_cell004.1, root088_m3_q4F_vhi_040_cell004.2, root088_m3_q4F_vhi_040_cell005.1, root088_m3_q4F_vhi_040_cell005.2, root088_m3_q4F_vhi_040_cell006.1, root088_m3_q4F_vhi_040_cell006.2, root088_m3_q4F_vhi_040_cell007.1, root088_m3_q4F_vhi_040_cell007.2, root088_m3_q4F_vhi_040_cell008.1, root088_m3_q4F_vhi_040_cell008.2, root088_m3_q4F_vhi_040_cell009.1, root088_m3_q4F_vhi_040_cell009.2, Bool.true_and]

/-- Breakpoints of cells 410..419 of piece `vhi` (q = 4). -/
def q4F_vhi_041_b : List QF := [
  (117, 128), (2341, 2560), (1171, 1280), (2343, 2560),
  (293, 320), (469, 512), (1173, 1280), (587, 640),
  (235, 256), (147, 160), (1177, 1280)]

private theorem root088_m3_q4F_vhi_041_cell000 :
    qlt (117, 128) (2341, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (117, 128) (2341, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell001 :
    qlt (2341, 2560) (1171, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2341, 2560) (1171, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell002 :
    qlt (1171, 1280) (2343, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1171, 1280) (2343, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell003 :
    qlt (2343, 2560) (293, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2343, 2560) (293, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell004 :
    qlt (293, 320) (469, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (293, 320) (469, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell005 :
    qlt (469, 512) (1173, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (469, 512) (1173, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell006 :
    qlt (1173, 1280) (587, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1173, 1280) (587, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell007 :
    qlt (587, 640) (235, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (587, 640) (235, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell008 :
    qlt (235, 256) (147, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (235, 256) (147, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_041_cell009 :
    qlt (147, 160) (1177, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (147, 160) (1177, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_041 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_041_b = true := by
  simp only [q4F_vhi_041_b, cellsOK, root088_m3_q4F_vhi_041_cell000.1, root088_m3_q4F_vhi_041_cell000.2, root088_m3_q4F_vhi_041_cell001.1, root088_m3_q4F_vhi_041_cell001.2, root088_m3_q4F_vhi_041_cell002.1, root088_m3_q4F_vhi_041_cell002.2, root088_m3_q4F_vhi_041_cell003.1, root088_m3_q4F_vhi_041_cell003.2, root088_m3_q4F_vhi_041_cell004.1, root088_m3_q4F_vhi_041_cell004.2, root088_m3_q4F_vhi_041_cell005.1, root088_m3_q4F_vhi_041_cell005.2, root088_m3_q4F_vhi_041_cell006.1, root088_m3_q4F_vhi_041_cell006.2, root088_m3_q4F_vhi_041_cell007.1, root088_m3_q4F_vhi_041_cell007.2, root088_m3_q4F_vhi_041_cell008.1, root088_m3_q4F_vhi_041_cell008.2, root088_m3_q4F_vhi_041_cell009.1, root088_m3_q4F_vhi_041_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
