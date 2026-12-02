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

/-- Breakpoints of cells 360..369 of piece `vlo` (q = 2). -/
def q2F_vlo_036_b : List QF := [
  (5377, 25600), (53919, 256000), (13517, 64000), (27183, 128000),
  (6833, 32000), (27481, 128000), (2763, 12800), (27779, 128000),
  (3491, 16000), (28077, 128000), (14113, 64000)]

private theorem root088_m3_q2F_vlo_036_cell000 :
    qlt (5377, 25600) (53919, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5377, 25600) (53919, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell001 :
    qlt (53919, 256000) (13517, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (53919, 256000) (13517, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell002 :
    qlt (13517, 64000) (27183, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13517, 64000) (27183, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell003 :
    qlt (27183, 128000) (6833, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27183, 128000) (6833, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell004 :
    qlt (6833, 32000) (27481, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6833, 32000) (27481, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell005 :
    qlt (27481, 128000) (2763, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27481, 128000) (2763, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell006 :
    qlt (2763, 12800) (27779, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2763, 12800) (27779, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell007 :
    qlt (27779, 128000) (3491, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27779, 128000) (3491, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell008 :
    qlt (3491, 16000) (28077, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3491, 16000) (28077, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_036_cell009 :
    qlt (28077, 128000) (14113, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28077, 128000) (14113, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_036 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_036_b = true := by
  simp only [q2F_vlo_036_b, cellsOK, root088_m3_q2F_vlo_036_cell000.1, root088_m3_q2F_vlo_036_cell000.2, root088_m3_q2F_vlo_036_cell001.1, root088_m3_q2F_vlo_036_cell001.2, root088_m3_q2F_vlo_036_cell002.1, root088_m3_q2F_vlo_036_cell002.2, root088_m3_q2F_vlo_036_cell003.1, root088_m3_q2F_vlo_036_cell003.2, root088_m3_q2F_vlo_036_cell004.1, root088_m3_q2F_vlo_036_cell004.2, root088_m3_q2F_vlo_036_cell005.1, root088_m3_q2F_vlo_036_cell005.2, root088_m3_q2F_vlo_036_cell006.1, root088_m3_q2F_vlo_036_cell006.2, root088_m3_q2F_vlo_036_cell007.1, root088_m3_q2F_vlo_036_cell007.2, root088_m3_q2F_vlo_036_cell008.1, root088_m3_q2F_vlo_036_cell008.2, root088_m3_q2F_vlo_036_cell009.1, root088_m3_q2F_vlo_036_cell009.2, Bool.true_and]

/-- Breakpoints of cells 370..379 of piece `vlo` (q = 2). -/
def q2F_vlo_037_b : List QF := [
  (14113, 64000), (227, 1024), (7131, 32000), (28673, 128000),
  (11499, 51200), (14411, 64000), (57793, 256000), (28971, 128000),
  (58091, 256000), (91, 400), (58389, 256000)]

private theorem root088_m3_q2F_vlo_037_cell000 :
    qlt (14113, 64000) (227, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14113, 64000) (227, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell001 :
    qlt (227, 1024) (7131, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (227, 1024) (7131, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell002 :
    qlt (7131, 32000) (28673, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7131, 32000) (28673, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell003 :
    qlt (28673, 128000) (11499, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28673, 128000) (11499, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell004 :
    qlt (11499, 51200) (14411, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11499, 51200) (14411, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell005 :
    qlt (14411, 64000) (57793, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14411, 64000) (57793, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell006 :
    qlt (57793, 256000) (28971, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (57793, 256000) (28971, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell007 :
    qlt (28971, 128000) (58091, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28971, 128000) (58091, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell008 :
    qlt (58091, 256000) (91, 400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (58091, 256000) (91, 400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_037_cell009 :
    qlt (91, 400) (58389, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (91, 400) (58389, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_037 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_037_b = true := by
  simp only [q2F_vlo_037_b, cellsOK, root088_m3_q2F_vlo_037_cell000.1, root088_m3_q2F_vlo_037_cell000.2, root088_m3_q2F_vlo_037_cell001.1, root088_m3_q2F_vlo_037_cell001.2, root088_m3_q2F_vlo_037_cell002.1, root088_m3_q2F_vlo_037_cell002.2, root088_m3_q2F_vlo_037_cell003.1, root088_m3_q2F_vlo_037_cell003.2, root088_m3_q2F_vlo_037_cell004.1, root088_m3_q2F_vlo_037_cell004.2, root088_m3_q2F_vlo_037_cell005.1, root088_m3_q2F_vlo_037_cell005.2, root088_m3_q2F_vlo_037_cell006.1, root088_m3_q2F_vlo_037_cell006.2, root088_m3_q2F_vlo_037_cell007.1, root088_m3_q2F_vlo_037_cell007.2, root088_m3_q2F_vlo_037_cell008.1, root088_m3_q2F_vlo_037_cell008.2, root088_m3_q2F_vlo_037_cell009.1, root088_m3_q2F_vlo_037_cell009.2, Bool.true_and]

/-- Breakpoints of cells 380..389 of piece `vlo` (q = 2). -/
def q2F_vlo_038_b : List QF := [
  (58389, 256000), (29269, 128000), (14709, 64000), (29567, 128000),
  (7429, 32000), (5973, 25600), (15007, 64000), (30163, 128000),
  (3789, 16000), (30461, 128000), (3061, 12800)]

private theorem root088_m3_q2F_vlo_038_cell000 :
    qlt (58389, 256000) (29269, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (58389, 256000) (29269, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell001 :
    qlt (29269, 128000) (14709, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29269, 128000) (14709, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell002 :
    qlt (14709, 64000) (29567, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14709, 64000) (29567, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell003 :
    qlt (29567, 128000) (7429, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29567, 128000) (7429, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell004 :
    qlt (7429, 32000) (5973, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7429, 32000) (5973, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell005 :
    qlt (5973, 25600) (15007, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5973, 25600) (15007, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell006 :
    qlt (15007, 64000) (30163, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15007, 64000) (30163, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell007 :
    qlt (30163, 128000) (3789, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30163, 128000) (3789, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell008 :
    qlt (3789, 16000) (30461, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3789, 16000) (30461, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_038_cell009 :
    qlt (30461, 128000) (3061, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30461, 128000) (3061, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_038 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_038_b = true := by
  simp only [q2F_vlo_038_b, cellsOK, root088_m3_q2F_vlo_038_cell000.1, root088_m3_q2F_vlo_038_cell000.2, root088_m3_q2F_vlo_038_cell001.1, root088_m3_q2F_vlo_038_cell001.2, root088_m3_q2F_vlo_038_cell002.1, root088_m3_q2F_vlo_038_cell002.2, root088_m3_q2F_vlo_038_cell003.1, root088_m3_q2F_vlo_038_cell003.2, root088_m3_q2F_vlo_038_cell004.1, root088_m3_q2F_vlo_038_cell004.2, root088_m3_q2F_vlo_038_cell005.1, root088_m3_q2F_vlo_038_cell005.2, root088_m3_q2F_vlo_038_cell006.1, root088_m3_q2F_vlo_038_cell006.2, root088_m3_q2F_vlo_038_cell007.1, root088_m3_q2F_vlo_038_cell007.2, root088_m3_q2F_vlo_038_cell008.1, root088_m3_q2F_vlo_038_cell008.2, root088_m3_q2F_vlo_038_cell009.1, root088_m3_q2F_vlo_038_cell009.2, Bool.true_and]

/-- Breakpoints of cells 390..399 of piece `vlo` (q = 2). -/
def q2F_vlo_039_b : List QF := [
  (3061, 12800), (30759, 128000), (7727, 32000), (31057, 128000),
  (15603, 64000), (6271, 25600), (1969, 8000), (31653, 128000),
  (15901, 64000), (31951, 128000), (321, 1280)]

private theorem root088_m3_q2F_vlo_039_cell000 :
    qlt (3061, 12800) (30759, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3061, 12800) (30759, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell001 :
    qlt (30759, 128000) (7727, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30759, 128000) (7727, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell002 :
    qlt (7727, 32000) (31057, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7727, 32000) (31057, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell003 :
    qlt (31057, 128000) (15603, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31057, 128000) (15603, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell004 :
    qlt (15603, 64000) (6271, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15603, 64000) (6271, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell005 :
    qlt (6271, 25600) (1969, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6271, 25600) (1969, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell006 :
    qlt (1969, 8000) (31653, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1969, 8000) (31653, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell007 :
    qlt (31653, 128000) (15901, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31653, 128000) (15901, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell008 :
    qlt (15901, 64000) (31951, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15901, 64000) (31951, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_039_cell009 :
    qlt (31951, 128000) (321, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31951, 128000) (321, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_039 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_039_b = true := by
  simp only [q2F_vlo_039_b, cellsOK, root088_m3_q2F_vlo_039_cell000.1, root088_m3_q2F_vlo_039_cell000.2, root088_m3_q2F_vlo_039_cell001.1, root088_m3_q2F_vlo_039_cell001.2, root088_m3_q2F_vlo_039_cell002.1, root088_m3_q2F_vlo_039_cell002.2, root088_m3_q2F_vlo_039_cell003.1, root088_m3_q2F_vlo_039_cell003.2, root088_m3_q2F_vlo_039_cell004.1, root088_m3_q2F_vlo_039_cell004.2, root088_m3_q2F_vlo_039_cell005.1, root088_m3_q2F_vlo_039_cell005.2, root088_m3_q2F_vlo_039_cell006.1, root088_m3_q2F_vlo_039_cell006.2, root088_m3_q2F_vlo_039_cell007.1, root088_m3_q2F_vlo_039_cell007.2, root088_m3_q2F_vlo_039_cell008.1, root088_m3_q2F_vlo_039_cell008.2, root088_m3_q2F_vlo_039_cell009.1, root088_m3_q2F_vlo_039_cell009.2, Bool.true_and]

/-- Breakpoints of cells 400..409 of piece `vlo` (q = 2). -/
def q2F_vlo_040_b : List QF := [
  (321, 1280), (32249, 128000), (16199, 64000), (32547, 128000),
  (4087, 16000), (6569, 25600), (16497, 64000), (33143, 128000),
  (8323, 32000), (33441, 128000), (3359, 12800)]

private theorem root088_m3_q2F_vlo_040_cell000 :
    qlt (321, 1280) (32249, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (321, 1280) (32249, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell001 :
    qlt (32249, 128000) (16199, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32249, 128000) (16199, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell002 :
    qlt (16199, 64000) (32547, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16199, 64000) (32547, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell003 :
    qlt (32547, 128000) (4087, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32547, 128000) (4087, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell004 :
    qlt (4087, 16000) (6569, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4087, 16000) (6569, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell005 :
    qlt (6569, 25600) (16497, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6569, 25600) (16497, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell006 :
    qlt (16497, 64000) (33143, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16497, 64000) (33143, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell007 :
    qlt (33143, 128000) (8323, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33143, 128000) (8323, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell008 :
    qlt (8323, 32000) (33441, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8323, 32000) (33441, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_040_cell009 :
    qlt (33441, 128000) (3359, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33441, 128000) (3359, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_040 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_040_b = true := by
  simp only [q2F_vlo_040_b, cellsOK, root088_m3_q2F_vlo_040_cell000.1, root088_m3_q2F_vlo_040_cell000.2, root088_m3_q2F_vlo_040_cell001.1, root088_m3_q2F_vlo_040_cell001.2, root088_m3_q2F_vlo_040_cell002.1, root088_m3_q2F_vlo_040_cell002.2, root088_m3_q2F_vlo_040_cell003.1, root088_m3_q2F_vlo_040_cell003.2, root088_m3_q2F_vlo_040_cell004.1, root088_m3_q2F_vlo_040_cell004.2, root088_m3_q2F_vlo_040_cell005.1, root088_m3_q2F_vlo_040_cell005.2, root088_m3_q2F_vlo_040_cell006.1, root088_m3_q2F_vlo_040_cell006.2, root088_m3_q2F_vlo_040_cell007.1, root088_m3_q2F_vlo_040_cell007.2, root088_m3_q2F_vlo_040_cell008.1, root088_m3_q2F_vlo_040_cell008.2, root088_m3_q2F_vlo_040_cell009.1, root088_m3_q2F_vlo_040_cell009.2, Bool.true_and]

/-- Breakpoints of cells 410..419 of piece `vlo` (q = 2). -/
def q2F_vlo_041_b : List QF := [
  (3359, 12800), (33739, 128000), (1059, 4000), (34037, 128000),
  (17093, 64000), (6867, 25600), (8621, 32000), (34633, 128000),
  (17391, 64000), (34931, 128000), (877, 3200)]

private theorem root088_m3_q2F_vlo_041_cell000 :
    qlt (3359, 12800) (33739, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3359, 12800) (33739, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell001 :
    qlt (33739, 128000) (1059, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33739, 128000) (1059, 4000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell002 :
    qlt (1059, 4000) (34037, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1059, 4000) (34037, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell003 :
    qlt (34037, 128000) (17093, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34037, 128000) (17093, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell004 :
    qlt (17093, 64000) (6867, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17093, 64000) (6867, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell005 :
    qlt (6867, 25600) (8621, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6867, 25600) (8621, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell006 :
    qlt (8621, 32000) (34633, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8621, 32000) (34633, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell007 :
    qlt (34633, 128000) (17391, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34633, 128000) (17391, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell008 :
    qlt (17391, 64000) (34931, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17391, 64000) (34931, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_041_cell009 :
    qlt (34931, 128000) (877, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34931, 128000) (877, 3200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_041 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_041_b = true := by
  simp only [q2F_vlo_041_b, cellsOK, root088_m3_q2F_vlo_041_cell000.1, root088_m3_q2F_vlo_041_cell000.2, root088_m3_q2F_vlo_041_cell001.1, root088_m3_q2F_vlo_041_cell001.2, root088_m3_q2F_vlo_041_cell002.1, root088_m3_q2F_vlo_041_cell002.2, root088_m3_q2F_vlo_041_cell003.1, root088_m3_q2F_vlo_041_cell003.2, root088_m3_q2F_vlo_041_cell004.1, root088_m3_q2F_vlo_041_cell004.2, root088_m3_q2F_vlo_041_cell005.1, root088_m3_q2F_vlo_041_cell005.2, root088_m3_q2F_vlo_041_cell006.1, root088_m3_q2F_vlo_041_cell006.2, root088_m3_q2F_vlo_041_cell007.1, root088_m3_q2F_vlo_041_cell007.2, root088_m3_q2F_vlo_041_cell008.1, root088_m3_q2F_vlo_041_cell008.2, root088_m3_q2F_vlo_041_cell009.1, root088_m3_q2F_vlo_041_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
