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

/-- Breakpoints of cells 540..549 of piece `vlo` (q = 2). -/
def q2F_vlo_054_b : List QF := [
  (331, 800), (53109, 128000), (26629, 64000), (53407, 128000),
  (13389, 32000), (10741, 25600), (26927, 64000), (54003, 128000),
  (6769, 16000), (54301, 128000), (1089, 2560)]

private theorem root088_m3_q2F_vlo_054_cell000 :
    qlt (331, 800) (53109, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (331, 800) (53109, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell001 :
    qlt (53109, 128000) (26629, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (53109, 128000) (26629, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell002 :
    qlt (26629, 64000) (53407, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26629, 64000) (53407, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell003 :
    qlt (53407, 128000) (13389, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (53407, 128000) (13389, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell004 :
    qlt (13389, 32000) (10741, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13389, 32000) (10741, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell005 :
    qlt (10741, 25600) (26927, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10741, 25600) (26927, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell006 :
    qlt (26927, 64000) (54003, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26927, 64000) (54003, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell007 :
    qlt (54003, 128000) (6769, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (54003, 128000) (6769, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell008 :
    qlt (6769, 16000) (54301, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6769, 16000) (54301, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_054_cell009 :
    qlt (54301, 128000) (1089, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (54301, 128000) (1089, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_054 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_054_b = true := by
  simp only [q2F_vlo_054_b, cellsOK, root088_m3_q2F_vlo_054_cell000.1, root088_m3_q2F_vlo_054_cell000.2, root088_m3_q2F_vlo_054_cell001.1, root088_m3_q2F_vlo_054_cell001.2, root088_m3_q2F_vlo_054_cell002.1, root088_m3_q2F_vlo_054_cell002.2, root088_m3_q2F_vlo_054_cell003.1, root088_m3_q2F_vlo_054_cell003.2, root088_m3_q2F_vlo_054_cell004.1, root088_m3_q2F_vlo_054_cell004.2, root088_m3_q2F_vlo_054_cell005.1, root088_m3_q2F_vlo_054_cell005.2, root088_m3_q2F_vlo_054_cell006.1, root088_m3_q2F_vlo_054_cell006.2, root088_m3_q2F_vlo_054_cell007.1, root088_m3_q2F_vlo_054_cell007.2, root088_m3_q2F_vlo_054_cell008.1, root088_m3_q2F_vlo_054_cell008.2, root088_m3_q2F_vlo_054_cell009.1, root088_m3_q2F_vlo_054_cell009.2, Bool.true_and]

/-- Breakpoints of cells 550..559 of piece `vlo` (q = 2). -/
def q2F_vlo_055_b : List QF := [
  (1089, 2560), (54599, 128000), (13687, 32000), (54897, 128000),
  (27523, 64000), (11039, 25600), (3459, 8000), (55493, 128000),
  (27821, 64000), (55791, 128000), (2797, 6400)]

private theorem root088_m3_q2F_vlo_055_cell000 :
    qlt (1089, 2560) (54599, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1089, 2560) (54599, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell001 :
    qlt (54599, 128000) (13687, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (54599, 128000) (13687, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell002 :
    qlt (13687, 32000) (54897, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13687, 32000) (54897, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell003 :
    qlt (54897, 128000) (27523, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (54897, 128000) (27523, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell004 :
    qlt (27523, 64000) (11039, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27523, 64000) (11039, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell005 :
    qlt (11039, 25600) (3459, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11039, 25600) (3459, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell006 :
    qlt (3459, 8000) (55493, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3459, 8000) (55493, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell007 :
    qlt (55493, 128000) (27821, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (55493, 128000) (27821, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell008 :
    qlt (27821, 64000) (55791, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27821, 64000) (55791, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_055_cell009 :
    qlt (55791, 128000) (2797, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (55791, 128000) (2797, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_055 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_055_b = true := by
  simp only [q2F_vlo_055_b, cellsOK, root088_m3_q2F_vlo_055_cell000.1, root088_m3_q2F_vlo_055_cell000.2, root088_m3_q2F_vlo_055_cell001.1, root088_m3_q2F_vlo_055_cell001.2, root088_m3_q2F_vlo_055_cell002.1, root088_m3_q2F_vlo_055_cell002.2, root088_m3_q2F_vlo_055_cell003.1, root088_m3_q2F_vlo_055_cell003.2, root088_m3_q2F_vlo_055_cell004.1, root088_m3_q2F_vlo_055_cell004.2, root088_m3_q2F_vlo_055_cell005.1, root088_m3_q2F_vlo_055_cell005.2, root088_m3_q2F_vlo_055_cell006.1, root088_m3_q2F_vlo_055_cell006.2, root088_m3_q2F_vlo_055_cell007.1, root088_m3_q2F_vlo_055_cell007.2, root088_m3_q2F_vlo_055_cell008.1, root088_m3_q2F_vlo_055_cell008.2, root088_m3_q2F_vlo_055_cell009.1, root088_m3_q2F_vlo_055_cell009.2, Bool.true_and]

/-- Breakpoints of cells 560..569 of piece `vlo` (q = 2). -/
def q2F_vlo_056_b : List QF := [
  (2797, 6400), (56089, 128000), (28119, 64000), (56387, 128000),
  (7067, 16000), (11337, 25600), (28417, 64000), (56983, 128000),
  (14283, 32000), (57281, 128000), (5743, 12800)]

private theorem root088_m3_q2F_vlo_056_cell000 :
    qlt (2797, 6400) (56089, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2797, 6400) (56089, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell001 :
    qlt (56089, 128000) (28119, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (56089, 128000) (28119, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell002 :
    qlt (28119, 64000) (56387, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28119, 64000) (56387, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell003 :
    qlt (56387, 128000) (7067, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (56387, 128000) (7067, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell004 :
    qlt (7067, 16000) (11337, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7067, 16000) (11337, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell005 :
    qlt (11337, 25600) (28417, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11337, 25600) (28417, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell006 :
    qlt (28417, 64000) (56983, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28417, 64000) (56983, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell007 :
    qlt (56983, 128000) (14283, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (56983, 128000) (14283, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell008 :
    qlt (14283, 32000) (57281, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14283, 32000) (57281, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_056_cell009 :
    qlt (57281, 128000) (5743, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (57281, 128000) (5743, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_056 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_056_b = true := by
  simp only [q2F_vlo_056_b, cellsOK, root088_m3_q2F_vlo_056_cell000.1, root088_m3_q2F_vlo_056_cell000.2, root088_m3_q2F_vlo_056_cell001.1, root088_m3_q2F_vlo_056_cell001.2, root088_m3_q2F_vlo_056_cell002.1, root088_m3_q2F_vlo_056_cell002.2, root088_m3_q2F_vlo_056_cell003.1, root088_m3_q2F_vlo_056_cell003.2, root088_m3_q2F_vlo_056_cell004.1, root088_m3_q2F_vlo_056_cell004.2, root088_m3_q2F_vlo_056_cell005.1, root088_m3_q2F_vlo_056_cell005.2, root088_m3_q2F_vlo_056_cell006.1, root088_m3_q2F_vlo_056_cell006.2, root088_m3_q2F_vlo_056_cell007.1, root088_m3_q2F_vlo_056_cell007.2, root088_m3_q2F_vlo_056_cell008.1, root088_m3_q2F_vlo_056_cell008.2, root088_m3_q2F_vlo_056_cell009.1, root088_m3_q2F_vlo_056_cell009.2, Bool.true_and]

/-- Breakpoints of cells 570..579 of piece `vlo` (q = 2). -/
def q2F_vlo_057_b : List QF := [
  (5743, 12800), (57579, 128000), (451, 1000), (57877, 128000),
  (29013, 64000), (2327, 5120), (14581, 32000), (58473, 128000),
  (29311, 64000), (58771, 128000), (1473, 3200)]

private theorem root088_m3_q2F_vlo_057_cell000 :
    qlt (5743, 12800) (57579, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5743, 12800) (57579, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell001 :
    qlt (57579, 128000) (451, 1000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (57579, 128000) (451, 1000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell002 :
    qlt (451, 1000) (57877, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (451, 1000) (57877, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell003 :
    qlt (57877, 128000) (29013, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (57877, 128000) (29013, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell004 :
    qlt (29013, 64000) (2327, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29013, 64000) (2327, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell005 :
    qlt (2327, 5120) (14581, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2327, 5120) (14581, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell006 :
    qlt (14581, 32000) (58473, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14581, 32000) (58473, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell007 :
    qlt (58473, 128000) (29311, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (58473, 128000) (29311, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell008 :
    qlt (29311, 64000) (58771, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29311, 64000) (58771, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_057_cell009 :
    qlt (58771, 128000) (1473, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (58771, 128000) (1473, 3200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_057 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_057_b = true := by
  simp only [q2F_vlo_057_b, cellsOK, root088_m3_q2F_vlo_057_cell000.1, root088_m3_q2F_vlo_057_cell000.2, root088_m3_q2F_vlo_057_cell001.1, root088_m3_q2F_vlo_057_cell001.2, root088_m3_q2F_vlo_057_cell002.1, root088_m3_q2F_vlo_057_cell002.2, root088_m3_q2F_vlo_057_cell003.1, root088_m3_q2F_vlo_057_cell003.2, root088_m3_q2F_vlo_057_cell004.1, root088_m3_q2F_vlo_057_cell004.2, root088_m3_q2F_vlo_057_cell005.1, root088_m3_q2F_vlo_057_cell005.2, root088_m3_q2F_vlo_057_cell006.1, root088_m3_q2F_vlo_057_cell006.2, root088_m3_q2F_vlo_057_cell007.1, root088_m3_q2F_vlo_057_cell007.2, root088_m3_q2F_vlo_057_cell008.1, root088_m3_q2F_vlo_057_cell008.2, root088_m3_q2F_vlo_057_cell009.1, root088_m3_q2F_vlo_057_cell009.2, Bool.true_and]

/-- Breakpoints of cells 580..589 of piece `vlo` (q = 2). -/
def q2F_vlo_058_b : List QF := [
  (1473, 3200), (59069, 128000), (29609, 64000), (59367, 128000),
  (14879, 32000), (11933, 25600), (29907, 64000), (59963, 128000),
  (3757, 8000), (60261, 128000), (6041, 12800)]

private theorem root088_m3_q2F_vlo_058_cell000 :
    qlt (1473, 3200) (59069, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1473, 3200) (59069, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell001 :
    qlt (59069, 128000) (29609, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (59069, 128000) (29609, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell002 :
    qlt (29609, 64000) (59367, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29609, 64000) (59367, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell003 :
    qlt (59367, 128000) (14879, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (59367, 128000) (14879, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell004 :
    qlt (14879, 32000) (11933, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14879, 32000) (11933, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell005 :
    qlt (11933, 25600) (29907, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11933, 25600) (29907, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell006 :
    qlt (29907, 64000) (59963, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29907, 64000) (59963, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell007 :
    qlt (59963, 128000) (3757, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (59963, 128000) (3757, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell008 :
    qlt (3757, 8000) (60261, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3757, 8000) (60261, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_058_cell009 :
    qlt (60261, 128000) (6041, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (60261, 128000) (6041, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_058 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_058_b = true := by
  simp only [q2F_vlo_058_b, cellsOK, root088_m3_q2F_vlo_058_cell000.1, root088_m3_q2F_vlo_058_cell000.2, root088_m3_q2F_vlo_058_cell001.1, root088_m3_q2F_vlo_058_cell001.2, root088_m3_q2F_vlo_058_cell002.1, root088_m3_q2F_vlo_058_cell002.2, root088_m3_q2F_vlo_058_cell003.1, root088_m3_q2F_vlo_058_cell003.2, root088_m3_q2F_vlo_058_cell004.1, root088_m3_q2F_vlo_058_cell004.2, root088_m3_q2F_vlo_058_cell005.1, root088_m3_q2F_vlo_058_cell005.2, root088_m3_q2F_vlo_058_cell006.1, root088_m3_q2F_vlo_058_cell006.2, root088_m3_q2F_vlo_058_cell007.1, root088_m3_q2F_vlo_058_cell007.2, root088_m3_q2F_vlo_058_cell008.1, root088_m3_q2F_vlo_058_cell008.2, root088_m3_q2F_vlo_058_cell009.1, root088_m3_q2F_vlo_058_cell009.2, Bool.true_and]

/-- Breakpoints of cells 590..599 of piece `vlo` (q = 2). -/
def q2F_vlo_059_b : List QF := [
  (6041, 12800), (60559, 128000), (15177, 32000), (60857, 128000),
  (30503, 64000), (12231, 25600), (7663, 16000), (61453, 128000),
  (30801, 64000), (61751, 128000), (619, 1280)]

private theorem root088_m3_q2F_vlo_059_cell000 :
    qlt (6041, 12800) (60559, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6041, 12800) (60559, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell001 :
    qlt (60559, 128000) (15177, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (60559, 128000) (15177, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell002 :
    qlt (15177, 32000) (60857, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15177, 32000) (60857, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell003 :
    qlt (60857, 128000) (30503, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (60857, 128000) (30503, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell004 :
    qlt (30503, 64000) (12231, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30503, 64000) (12231, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell005 :
    qlt (12231, 25600) (7663, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12231, 25600) (7663, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell006 :
    qlt (7663, 16000) (61453, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7663, 16000) (61453, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell007 :
    qlt (61453, 128000) (30801, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (61453, 128000) (30801, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell008 :
    qlt (30801, 64000) (61751, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30801, 64000) (61751, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_059_cell009 :
    qlt (61751, 128000) (619, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (61751, 128000) (619, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_059 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_059_b = true := by
  simp only [q2F_vlo_059_b, cellsOK, root088_m3_q2F_vlo_059_cell000.1, root088_m3_q2F_vlo_059_cell000.2, root088_m3_q2F_vlo_059_cell001.1, root088_m3_q2F_vlo_059_cell001.2, root088_m3_q2F_vlo_059_cell002.1, root088_m3_q2F_vlo_059_cell002.2, root088_m3_q2F_vlo_059_cell003.1, root088_m3_q2F_vlo_059_cell003.2, root088_m3_q2F_vlo_059_cell004.1, root088_m3_q2F_vlo_059_cell004.2, root088_m3_q2F_vlo_059_cell005.1, root088_m3_q2F_vlo_059_cell005.2, root088_m3_q2F_vlo_059_cell006.1, root088_m3_q2F_vlo_059_cell006.2, root088_m3_q2F_vlo_059_cell007.1, root088_m3_q2F_vlo_059_cell007.2, root088_m3_q2F_vlo_059_cell008.1, root088_m3_q2F_vlo_059_cell008.2, root088_m3_q2F_vlo_059_cell009.1, root088_m3_q2F_vlo_059_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
