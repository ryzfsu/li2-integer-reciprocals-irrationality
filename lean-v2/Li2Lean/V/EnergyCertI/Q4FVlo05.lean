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

/-- Breakpoints of cells 350..359 of piece `vlo` (q = 4). -/
def q4F_vlo_035_b : List QF := [
  (227, 1024), (7131, 32000), (28673, 128000), (14411, 64000),
  (28971, 128000), (91, 400), (29269, 128000), (14709, 64000),
  (29567, 128000), (7429, 32000), (5973, 25600)]

private theorem root088_m3_q4F_vlo_035_cell000 :
    qlt (227, 1024) (7131, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (227, 1024) (7131, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell001 :
    qlt (7131, 32000) (28673, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7131, 32000) (28673, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell002 :
    qlt (28673, 128000) (14411, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28673, 128000) (14411, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell003 :
    qlt (14411, 64000) (28971, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14411, 64000) (28971, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell004 :
    qlt (28971, 128000) (91, 400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28971, 128000) (91, 400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell005 :
    qlt (91, 400) (29269, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (91, 400) (29269, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell006 :
    qlt (29269, 128000) (14709, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29269, 128000) (14709, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell007 :
    qlt (14709, 64000) (29567, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14709, 64000) (29567, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell008 :
    qlt (29567, 128000) (7429, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29567, 128000) (7429, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_035_cell009 :
    qlt (7429, 32000) (5973, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7429, 32000) (5973, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_035 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_035_b = true := by
  simp only [q4F_vlo_035_b, cellsOK, root088_m3_q4F_vlo_035_cell000.1, root088_m3_q4F_vlo_035_cell000.2, root088_m3_q4F_vlo_035_cell001.1, root088_m3_q4F_vlo_035_cell001.2, root088_m3_q4F_vlo_035_cell002.1, root088_m3_q4F_vlo_035_cell002.2, root088_m3_q4F_vlo_035_cell003.1, root088_m3_q4F_vlo_035_cell003.2, root088_m3_q4F_vlo_035_cell004.1, root088_m3_q4F_vlo_035_cell004.2, root088_m3_q4F_vlo_035_cell005.1, root088_m3_q4F_vlo_035_cell005.2, root088_m3_q4F_vlo_035_cell006.1, root088_m3_q4F_vlo_035_cell006.2, root088_m3_q4F_vlo_035_cell007.1, root088_m3_q4F_vlo_035_cell007.2, root088_m3_q4F_vlo_035_cell008.1, root088_m3_q4F_vlo_035_cell008.2, root088_m3_q4F_vlo_035_cell009.1, root088_m3_q4F_vlo_035_cell009.2, Bool.true_and]

/-- Breakpoints of cells 360..369 of piece `vlo` (q = 4). -/
def q4F_vlo_036_b : List QF := [
  (5973, 25600), (15007, 64000), (30163, 128000), (3789, 16000),
  (30461, 128000), (3061, 12800), (30759, 128000), (7727, 32000),
  (31057, 128000), (15603, 64000), (6271, 25600)]

private theorem root088_m3_q4F_vlo_036_cell000 :
    qlt (5973, 25600) (15007, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5973, 25600) (15007, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell001 :
    qlt (15007, 64000) (30163, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15007, 64000) (30163, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell002 :
    qlt (30163, 128000) (3789, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30163, 128000) (3789, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell003 :
    qlt (3789, 16000) (30461, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3789, 16000) (30461, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell004 :
    qlt (30461, 128000) (3061, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30461, 128000) (3061, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell005 :
    qlt (3061, 12800) (30759, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3061, 12800) (30759, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell006 :
    qlt (30759, 128000) (7727, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30759, 128000) (7727, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell007 :
    qlt (7727, 32000) (31057, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7727, 32000) (31057, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell008 :
    qlt (31057, 128000) (15603, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31057, 128000) (15603, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_036_cell009 :
    qlt (15603, 64000) (6271, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15603, 64000) (6271, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_036 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_036_b = true := by
  simp only [q4F_vlo_036_b, cellsOK, root088_m3_q4F_vlo_036_cell000.1, root088_m3_q4F_vlo_036_cell000.2, root088_m3_q4F_vlo_036_cell001.1, root088_m3_q4F_vlo_036_cell001.2, root088_m3_q4F_vlo_036_cell002.1, root088_m3_q4F_vlo_036_cell002.2, root088_m3_q4F_vlo_036_cell003.1, root088_m3_q4F_vlo_036_cell003.2, root088_m3_q4F_vlo_036_cell004.1, root088_m3_q4F_vlo_036_cell004.2, root088_m3_q4F_vlo_036_cell005.1, root088_m3_q4F_vlo_036_cell005.2, root088_m3_q4F_vlo_036_cell006.1, root088_m3_q4F_vlo_036_cell006.2, root088_m3_q4F_vlo_036_cell007.1, root088_m3_q4F_vlo_036_cell007.2, root088_m3_q4F_vlo_036_cell008.1, root088_m3_q4F_vlo_036_cell008.2, root088_m3_q4F_vlo_036_cell009.1, root088_m3_q4F_vlo_036_cell009.2, Bool.true_and]

/-- Breakpoints of cells 370..379 of piece `vlo` (q = 4). -/
def q4F_vlo_037_b : List QF := [
  (6271, 25600), (1969, 8000), (31653, 128000), (15901, 64000),
  (31951, 128000), (321, 1280), (32249, 128000), (16199, 64000),
  (32547, 128000), (4087, 16000), (6569, 25600)]

private theorem root088_m3_q4F_vlo_037_cell000 :
    qlt (6271, 25600) (1969, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6271, 25600) (1969, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell001 :
    qlt (1969, 8000) (31653, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1969, 8000) (31653, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell002 :
    qlt (31653, 128000) (15901, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31653, 128000) (15901, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell003 :
    qlt (15901, 64000) (31951, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15901, 64000) (31951, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell004 :
    qlt (31951, 128000) (321, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31951, 128000) (321, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell005 :
    qlt (321, 1280) (32249, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (321, 1280) (32249, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell006 :
    qlt (32249, 128000) (16199, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32249, 128000) (16199, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell007 :
    qlt (16199, 64000) (32547, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16199, 64000) (32547, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell008 :
    qlt (32547, 128000) (4087, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32547, 128000) (4087, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_037_cell009 :
    qlt (4087, 16000) (6569, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4087, 16000) (6569, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_037 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_037_b = true := by
  simp only [q4F_vlo_037_b, cellsOK, root088_m3_q4F_vlo_037_cell000.1, root088_m3_q4F_vlo_037_cell000.2, root088_m3_q4F_vlo_037_cell001.1, root088_m3_q4F_vlo_037_cell001.2, root088_m3_q4F_vlo_037_cell002.1, root088_m3_q4F_vlo_037_cell002.2, root088_m3_q4F_vlo_037_cell003.1, root088_m3_q4F_vlo_037_cell003.2, root088_m3_q4F_vlo_037_cell004.1, root088_m3_q4F_vlo_037_cell004.2, root088_m3_q4F_vlo_037_cell005.1, root088_m3_q4F_vlo_037_cell005.2, root088_m3_q4F_vlo_037_cell006.1, root088_m3_q4F_vlo_037_cell006.2, root088_m3_q4F_vlo_037_cell007.1, root088_m3_q4F_vlo_037_cell007.2, root088_m3_q4F_vlo_037_cell008.1, root088_m3_q4F_vlo_037_cell008.2, root088_m3_q4F_vlo_037_cell009.1, root088_m3_q4F_vlo_037_cell009.2, Bool.true_and]

/-- Breakpoints of cells 380..389 of piece `vlo` (q = 4). -/
def q4F_vlo_038_b : List QF := [
  (6569, 25600), (16497, 64000), (33143, 128000), (8323, 32000),
  (33441, 128000), (3359, 12800), (33739, 128000), (1059, 4000),
  (34037, 128000), (17093, 64000), (6867, 25600)]

private theorem root088_m3_q4F_vlo_038_cell000 :
    qlt (6569, 25600) (16497, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6569, 25600) (16497, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell001 :
    qlt (16497, 64000) (33143, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16497, 64000) (33143, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell002 :
    qlt (33143, 128000) (8323, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33143, 128000) (8323, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell003 :
    qlt (8323, 32000) (33441, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8323, 32000) (33441, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell004 :
    qlt (33441, 128000) (3359, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33441, 128000) (3359, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell005 :
    qlt (3359, 12800) (33739, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3359, 12800) (33739, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell006 :
    qlt (33739, 128000) (1059, 4000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33739, 128000) (1059, 4000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell007 :
    qlt (1059, 4000) (34037, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1059, 4000) (34037, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell008 :
    qlt (34037, 128000) (17093, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34037, 128000) (17093, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_038_cell009 :
    qlt (17093, 64000) (6867, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17093, 64000) (6867, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_038 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_038_b = true := by
  simp only [q4F_vlo_038_b, cellsOK, root088_m3_q4F_vlo_038_cell000.1, root088_m3_q4F_vlo_038_cell000.2, root088_m3_q4F_vlo_038_cell001.1, root088_m3_q4F_vlo_038_cell001.2, root088_m3_q4F_vlo_038_cell002.1, root088_m3_q4F_vlo_038_cell002.2, root088_m3_q4F_vlo_038_cell003.1, root088_m3_q4F_vlo_038_cell003.2, root088_m3_q4F_vlo_038_cell004.1, root088_m3_q4F_vlo_038_cell004.2, root088_m3_q4F_vlo_038_cell005.1, root088_m3_q4F_vlo_038_cell005.2, root088_m3_q4F_vlo_038_cell006.1, root088_m3_q4F_vlo_038_cell006.2, root088_m3_q4F_vlo_038_cell007.1, root088_m3_q4F_vlo_038_cell007.2, root088_m3_q4F_vlo_038_cell008.1, root088_m3_q4F_vlo_038_cell008.2, root088_m3_q4F_vlo_038_cell009.1, root088_m3_q4F_vlo_038_cell009.2, Bool.true_and]

/-- Breakpoints of cells 390..399 of piece `vlo` (q = 4). -/
def q4F_vlo_039_b : List QF := [
  (6867, 25600), (8621, 32000), (34633, 128000), (17391, 64000),
  (34931, 128000), (877, 3200), (35229, 128000), (17689, 64000),
  (35527, 128000), (8919, 32000), (1433, 5120)]

private theorem root088_m3_q4F_vlo_039_cell000 :
    qlt (6867, 25600) (8621, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6867, 25600) (8621, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell001 :
    qlt (8621, 32000) (34633, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8621, 32000) (34633, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell002 :
    qlt (34633, 128000) (17391, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34633, 128000) (17391, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell003 :
    qlt (17391, 64000) (34931, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17391, 64000) (34931, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell004 :
    qlt (34931, 128000) (877, 3200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34931, 128000) (877, 3200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell005 :
    qlt (877, 3200) (35229, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (877, 3200) (35229, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell006 :
    qlt (35229, 128000) (17689, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35229, 128000) (17689, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell007 :
    qlt (17689, 64000) (35527, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17689, 64000) (35527, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell008 :
    qlt (35527, 128000) (8919, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35527, 128000) (8919, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_039_cell009 :
    qlt (8919, 32000) (1433, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8919, 32000) (1433, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_039 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_039_b = true := by
  simp only [q4F_vlo_039_b, cellsOK, root088_m3_q4F_vlo_039_cell000.1, root088_m3_q4F_vlo_039_cell000.2, root088_m3_q4F_vlo_039_cell001.1, root088_m3_q4F_vlo_039_cell001.2, root088_m3_q4F_vlo_039_cell002.1, root088_m3_q4F_vlo_039_cell002.2, root088_m3_q4F_vlo_039_cell003.1, root088_m3_q4F_vlo_039_cell003.2, root088_m3_q4F_vlo_039_cell004.1, root088_m3_q4F_vlo_039_cell004.2, root088_m3_q4F_vlo_039_cell005.1, root088_m3_q4F_vlo_039_cell005.2, root088_m3_q4F_vlo_039_cell006.1, root088_m3_q4F_vlo_039_cell006.2, root088_m3_q4F_vlo_039_cell007.1, root088_m3_q4F_vlo_039_cell007.2, root088_m3_q4F_vlo_039_cell008.1, root088_m3_q4F_vlo_039_cell008.2, root088_m3_q4F_vlo_039_cell009.1, root088_m3_q4F_vlo_039_cell009.2, Bool.true_and]

/-- Breakpoints of cells 400..409 of piece `vlo` (q = 4). -/
def q4F_vlo_040_b : List QF := [
  (1433, 5120), (17987, 64000), (36123, 128000), (2267, 8000),
  (36421, 128000), (3657, 12800), (36719, 128000), (9217, 32000),
  (37017, 128000), (18583, 64000), (7463, 25600)]

private theorem root088_m3_q4F_vlo_040_cell000 :
    qlt (1433, 5120) (17987, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1433, 5120) (17987, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell001 :
    qlt (17987, 64000) (36123, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17987, 64000) (36123, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell002 :
    qlt (36123, 128000) (2267, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36123, 128000) (2267, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell003 :
    qlt (2267, 8000) (36421, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2267, 8000) (36421, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell004 :
    qlt (36421, 128000) (3657, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36421, 128000) (3657, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell005 :
    qlt (3657, 12800) (36719, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3657, 12800) (36719, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell006 :
    qlt (36719, 128000) (9217, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36719, 128000) (9217, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell007 :
    qlt (9217, 32000) (37017, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9217, 32000) (37017, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell008 :
    qlt (37017, 128000) (18583, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37017, 128000) (18583, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_040_cell009 :
    qlt (18583, 64000) (7463, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18583, 64000) (7463, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_040 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_040_b = true := by
  simp only [q4F_vlo_040_b, cellsOK, root088_m3_q4F_vlo_040_cell000.1, root088_m3_q4F_vlo_040_cell000.2, root088_m3_q4F_vlo_040_cell001.1, root088_m3_q4F_vlo_040_cell001.2, root088_m3_q4F_vlo_040_cell002.1, root088_m3_q4F_vlo_040_cell002.2, root088_m3_q4F_vlo_040_cell003.1, root088_m3_q4F_vlo_040_cell003.2, root088_m3_q4F_vlo_040_cell004.1, root088_m3_q4F_vlo_040_cell004.2, root088_m3_q4F_vlo_040_cell005.1, root088_m3_q4F_vlo_040_cell005.2, root088_m3_q4F_vlo_040_cell006.1, root088_m3_q4F_vlo_040_cell006.2, root088_m3_q4F_vlo_040_cell007.1, root088_m3_q4F_vlo_040_cell007.2, root088_m3_q4F_vlo_040_cell008.1, root088_m3_q4F_vlo_040_cell008.2, root088_m3_q4F_vlo_040_cell009.1, root088_m3_q4F_vlo_040_cell009.2, Bool.true_and]

/-- Breakpoints of cells 410..419 of piece `vlo` (q = 4). -/
def q4F_vlo_041_b : List QF := [
  (7463, 25600), (4683, 16000), (37613, 128000), (18881, 64000),
  (37911, 128000), (1903, 6400), (38209, 128000), (19179, 64000),
  (38507, 128000), (151, 500), (7761, 25600)]

private theorem root088_m3_q4F_vlo_041_cell000 :
    qlt (7463, 25600) (4683, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7463, 25600) (4683, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell001 :
    qlt (4683, 16000) (37613, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4683, 16000) (37613, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell002 :
    qlt (37613, 128000) (18881, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37613, 128000) (18881, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell003 :
    qlt (18881, 64000) (37911, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18881, 64000) (37911, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell004 :
    qlt (37911, 128000) (1903, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37911, 128000) (1903, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell005 :
    qlt (1903, 6400) (38209, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1903, 6400) (38209, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell006 :
    qlt (38209, 128000) (19179, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (38209, 128000) (19179, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell007 :
    qlt (19179, 64000) (38507, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (19179, 64000) (38507, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell008 :
    qlt (38507, 128000) (151, 500) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (38507, 128000) (151, 500)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_041_cell009 :
    qlt (151, 500) (7761, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (151, 500) (7761, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_041 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_041_b = true := by
  simp only [q4F_vlo_041_b, cellsOK, root088_m3_q4F_vlo_041_cell000.1, root088_m3_q4F_vlo_041_cell000.2, root088_m3_q4F_vlo_041_cell001.1, root088_m3_q4F_vlo_041_cell001.2, root088_m3_q4F_vlo_041_cell002.1, root088_m3_q4F_vlo_041_cell002.2, root088_m3_q4F_vlo_041_cell003.1, root088_m3_q4F_vlo_041_cell003.2, root088_m3_q4F_vlo_041_cell004.1, root088_m3_q4F_vlo_041_cell004.2, root088_m3_q4F_vlo_041_cell005.1, root088_m3_q4F_vlo_041_cell005.2, root088_m3_q4F_vlo_041_cell006.1, root088_m3_q4F_vlo_041_cell006.2, root088_m3_q4F_vlo_041_cell007.1, root088_m3_q4F_vlo_041_cell007.2, root088_m3_q4F_vlo_041_cell008.1, root088_m3_q4F_vlo_041_cell008.2, root088_m3_q4F_vlo_041_cell009.1, root088_m3_q4F_vlo_041_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
