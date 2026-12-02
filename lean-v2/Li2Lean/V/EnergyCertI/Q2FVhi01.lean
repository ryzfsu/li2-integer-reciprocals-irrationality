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

/-- Breakpoints of cells 60..69 of piece `vhi` (q = 2). -/
def q2F_vhi_006_b : List QF := [
  (207, 320), (829, 1280), (83, 128), (831, 1280),
  (13, 20), (833, 1280), (417, 640), (167, 256),
  (209, 320), (837, 1280), (419, 640)]

private theorem root088_m3_q2F_vhi_006_cell000 :
    qlt (207, 320) (829, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (207, 320) (829, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell001 :
    qlt (829, 1280) (83, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (829, 1280) (83, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell002 :
    qlt (83, 128) (831, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (83, 128) (831, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell003 :
    qlt (831, 1280) (13, 20) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (831, 1280) (13, 20)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell004 :
    qlt (13, 20) (833, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (13, 20) (833, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell005 :
    qlt (833, 1280) (417, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (833, 1280) (417, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell006 :
    qlt (417, 640) (167, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (417, 640) (167, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell007 :
    qlt (167, 256) (209, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (167, 256) (209, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell008 :
    qlt (209, 320) (837, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (209, 320) (837, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_006_cell009 :
    qlt (837, 1280) (419, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (837, 1280) (419, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_006 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_006_b = true := by
  simp only [q2F_vhi_006_b, cellsOK, root088_m3_q2F_vhi_006_cell000.1, root088_m3_q2F_vhi_006_cell000.2, root088_m3_q2F_vhi_006_cell001.1, root088_m3_q2F_vhi_006_cell001.2, root088_m3_q2F_vhi_006_cell002.1, root088_m3_q2F_vhi_006_cell002.2, root088_m3_q2F_vhi_006_cell003.1, root088_m3_q2F_vhi_006_cell003.2, root088_m3_q2F_vhi_006_cell004.1, root088_m3_q2F_vhi_006_cell004.2, root088_m3_q2F_vhi_006_cell005.1, root088_m3_q2F_vhi_006_cell005.2, root088_m3_q2F_vhi_006_cell006.1, root088_m3_q2F_vhi_006_cell006.2, root088_m3_q2F_vhi_006_cell007.1, root088_m3_q2F_vhi_006_cell007.2, root088_m3_q2F_vhi_006_cell008.1, root088_m3_q2F_vhi_006_cell008.2, root088_m3_q2F_vhi_006_cell009.1, root088_m3_q2F_vhi_006_cell009.2, Bool.true_and]

/-- Breakpoints of cells 70..79 of piece `vhi` (q = 2). -/
def q2F_vhi_007_b : List QF := [
  (419, 640), (839, 1280), (21, 32), (841, 1280),
  (421, 640), (843, 1280), (211, 320), (169, 256),
  (423, 640), (847, 1280), (53, 80)]

private theorem root088_m3_q2F_vhi_007_cell000 :
    qlt (419, 640) (839, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (419, 640) (839, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell001 :
    qlt (839, 1280) (21, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (839, 1280) (21, 32)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell002 :
    qlt (21, 32) (841, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (21, 32) (841, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell003 :
    qlt (841, 1280) (421, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (841, 1280) (421, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell004 :
    qlt (421, 640) (843, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (421, 640) (843, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell005 :
    qlt (843, 1280) (211, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (843, 1280) (211, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell006 :
    qlt (211, 320) (169, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (211, 320) (169, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell007 :
    qlt (169, 256) (423, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (169, 256) (423, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell008 :
    qlt (423, 640) (847, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (423, 640) (847, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_007_cell009 :
    qlt (847, 1280) (53, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (847, 1280) (53, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_007 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_007_b = true := by
  simp only [q2F_vhi_007_b, cellsOK, root088_m3_q2F_vhi_007_cell000.1, root088_m3_q2F_vhi_007_cell000.2, root088_m3_q2F_vhi_007_cell001.1, root088_m3_q2F_vhi_007_cell001.2, root088_m3_q2F_vhi_007_cell002.1, root088_m3_q2F_vhi_007_cell002.2, root088_m3_q2F_vhi_007_cell003.1, root088_m3_q2F_vhi_007_cell003.2, root088_m3_q2F_vhi_007_cell004.1, root088_m3_q2F_vhi_007_cell004.2, root088_m3_q2F_vhi_007_cell005.1, root088_m3_q2F_vhi_007_cell005.2, root088_m3_q2F_vhi_007_cell006.1, root088_m3_q2F_vhi_007_cell006.2, root088_m3_q2F_vhi_007_cell007.1, root088_m3_q2F_vhi_007_cell007.2, root088_m3_q2F_vhi_007_cell008.1, root088_m3_q2F_vhi_007_cell008.2, root088_m3_q2F_vhi_007_cell009.1, root088_m3_q2F_vhi_007_cell009.2, Bool.true_and]

/-- Breakpoints of cells 80..89 of piece `vhi` (q = 2). -/
def q2F_vhi_008_b : List QF := [
  (53, 80), (849, 1280), (85, 128), (851, 1280),
  (213, 320), (853, 1280), (427, 640), (171, 256),
  (107, 160), (857, 1280), (429, 640)]

private theorem root088_m3_q2F_vhi_008_cell000 :
    qlt (53, 80) (849, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (53, 80) (849, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell001 :
    qlt (849, 1280) (85, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (849, 1280) (85, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell002 :
    qlt (85, 128) (851, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (85, 128) (851, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell003 :
    qlt (851, 1280) (213, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (851, 1280) (213, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell004 :
    qlt (213, 320) (853, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (213, 320) (853, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell005 :
    qlt (853, 1280) (427, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (853, 1280) (427, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell006 :
    qlt (427, 640) (171, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (427, 640) (171, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell007 :
    qlt (171, 256) (107, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (171, 256) (107, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell008 :
    qlt (107, 160) (857, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (107, 160) (857, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_008_cell009 :
    qlt (857, 1280) (429, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (857, 1280) (429, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_008 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_008_b = true := by
  simp only [q2F_vhi_008_b, cellsOK, root088_m3_q2F_vhi_008_cell000.1, root088_m3_q2F_vhi_008_cell000.2, root088_m3_q2F_vhi_008_cell001.1, root088_m3_q2F_vhi_008_cell001.2, root088_m3_q2F_vhi_008_cell002.1, root088_m3_q2F_vhi_008_cell002.2, root088_m3_q2F_vhi_008_cell003.1, root088_m3_q2F_vhi_008_cell003.2, root088_m3_q2F_vhi_008_cell004.1, root088_m3_q2F_vhi_008_cell004.2, root088_m3_q2F_vhi_008_cell005.1, root088_m3_q2F_vhi_008_cell005.2, root088_m3_q2F_vhi_008_cell006.1, root088_m3_q2F_vhi_008_cell006.2, root088_m3_q2F_vhi_008_cell007.1, root088_m3_q2F_vhi_008_cell007.2, root088_m3_q2F_vhi_008_cell008.1, root088_m3_q2F_vhi_008_cell008.2, root088_m3_q2F_vhi_008_cell009.1, root088_m3_q2F_vhi_008_cell009.2, Bool.true_and]

/-- Breakpoints of cells 90..99 of piece `vhi` (q = 2). -/
def q2F_vhi_009_b : List QF := [
  (429, 640), (859, 1280), (43, 64), (861, 1280),
  (431, 640), (863, 1280), (27, 40), (173, 256),
  (433, 640), (867, 1280), (217, 320)]

private theorem root088_m3_q2F_vhi_009_cell000 :
    qlt (429, 640) (859, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (429, 640) (859, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell001 :
    qlt (859, 1280) (43, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (859, 1280) (43, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell002 :
    qlt (43, 64) (861, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (43, 64) (861, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell003 :
    qlt (861, 1280) (431, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (861, 1280) (431, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell004 :
    qlt (431, 640) (863, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (431, 640) (863, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell005 :
    qlt (863, 1280) (27, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (863, 1280) (27, 40)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell006 :
    qlt (27, 40) (173, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (27, 40) (173, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell007 :
    qlt (173, 256) (433, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (173, 256) (433, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell008 :
    qlt (433, 640) (867, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (433, 640) (867, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_009_cell009 :
    qlt (867, 1280) (217, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (867, 1280) (217, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_009 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_009_b = true := by
  simp only [q2F_vhi_009_b, cellsOK, root088_m3_q2F_vhi_009_cell000.1, root088_m3_q2F_vhi_009_cell000.2, root088_m3_q2F_vhi_009_cell001.1, root088_m3_q2F_vhi_009_cell001.2, root088_m3_q2F_vhi_009_cell002.1, root088_m3_q2F_vhi_009_cell002.2, root088_m3_q2F_vhi_009_cell003.1, root088_m3_q2F_vhi_009_cell003.2, root088_m3_q2F_vhi_009_cell004.1, root088_m3_q2F_vhi_009_cell004.2, root088_m3_q2F_vhi_009_cell005.1, root088_m3_q2F_vhi_009_cell005.2, root088_m3_q2F_vhi_009_cell006.1, root088_m3_q2F_vhi_009_cell006.2, root088_m3_q2F_vhi_009_cell007.1, root088_m3_q2F_vhi_009_cell007.2, root088_m3_q2F_vhi_009_cell008.1, root088_m3_q2F_vhi_009_cell008.2, root088_m3_q2F_vhi_009_cell009.1, root088_m3_q2F_vhi_009_cell009.2, Bool.true_and]

/-- Breakpoints of cells 100..109 of piece `vhi` (q = 2). -/
def q2F_vhi_010_b : List QF := [
  (217, 320), (869, 1280), (87, 128), (871, 1280),
  (109, 160), (873, 1280), (437, 640), (175, 256),
  (219, 320), (877, 1280), (439, 640)]

private theorem root088_m3_q2F_vhi_010_cell000 :
    qlt (217, 320) (869, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (217, 320) (869, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell001 :
    qlt (869, 1280) (87, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (869, 1280) (87, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell002 :
    qlt (87, 128) (871, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (87, 128) (871, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell003 :
    qlt (871, 1280) (109, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (871, 1280) (109, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell004 :
    qlt (109, 160) (873, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (109, 160) (873, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell005 :
    qlt (873, 1280) (437, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (873, 1280) (437, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell006 :
    qlt (437, 640) (175, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (437, 640) (175, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell007 :
    qlt (175, 256) (219, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (175, 256) (219, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell008 :
    qlt (219, 320) (877, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (219, 320) (877, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_010_cell009 :
    qlt (877, 1280) (439, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (877, 1280) (439, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_010 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_010_b = true := by
  simp only [q2F_vhi_010_b, cellsOK, root088_m3_q2F_vhi_010_cell000.1, root088_m3_q2F_vhi_010_cell000.2, root088_m3_q2F_vhi_010_cell001.1, root088_m3_q2F_vhi_010_cell001.2, root088_m3_q2F_vhi_010_cell002.1, root088_m3_q2F_vhi_010_cell002.2, root088_m3_q2F_vhi_010_cell003.1, root088_m3_q2F_vhi_010_cell003.2, root088_m3_q2F_vhi_010_cell004.1, root088_m3_q2F_vhi_010_cell004.2, root088_m3_q2F_vhi_010_cell005.1, root088_m3_q2F_vhi_010_cell005.2, root088_m3_q2F_vhi_010_cell006.1, root088_m3_q2F_vhi_010_cell006.2, root088_m3_q2F_vhi_010_cell007.1, root088_m3_q2F_vhi_010_cell007.2, root088_m3_q2F_vhi_010_cell008.1, root088_m3_q2F_vhi_010_cell008.2, root088_m3_q2F_vhi_010_cell009.1, root088_m3_q2F_vhi_010_cell009.2, Bool.true_and]

/-- Breakpoints of cells 110..119 of piece `vhi` (q = 2). -/
def q2F_vhi_011_b : List QF := [
  (439, 640), (879, 1280), (11, 16), (881, 1280),
  (441, 640), (883, 1280), (221, 320), (177, 256),
  (443, 640), (887, 1280), (111, 160)]

private theorem root088_m3_q2F_vhi_011_cell000 :
    qlt (439, 640) (879, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (439, 640) (879, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell001 :
    qlt (879, 1280) (11, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (879, 1280) (11, 16)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell002 :
    qlt (11, 16) (881, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (11, 16) (881, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell003 :
    qlt (881, 1280) (441, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (881, 1280) (441, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell004 :
    qlt (441, 640) (883, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (441, 640) (883, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell005 :
    qlt (883, 1280) (221, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (883, 1280) (221, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell006 :
    qlt (221, 320) (177, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (221, 320) (177, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell007 :
    qlt (177, 256) (443, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (177, 256) (443, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell008 :
    qlt (443, 640) (887, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (443, 640) (887, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_011_cell009 :
    qlt (887, 1280) (111, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (887, 1280) (111, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_011 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_011_b = true := by
  simp only [q2F_vhi_011_b, cellsOK, root088_m3_q2F_vhi_011_cell000.1, root088_m3_q2F_vhi_011_cell000.2, root088_m3_q2F_vhi_011_cell001.1, root088_m3_q2F_vhi_011_cell001.2, root088_m3_q2F_vhi_011_cell002.1, root088_m3_q2F_vhi_011_cell002.2, root088_m3_q2F_vhi_011_cell003.1, root088_m3_q2F_vhi_011_cell003.2, root088_m3_q2F_vhi_011_cell004.1, root088_m3_q2F_vhi_011_cell004.2, root088_m3_q2F_vhi_011_cell005.1, root088_m3_q2F_vhi_011_cell005.2, root088_m3_q2F_vhi_011_cell006.1, root088_m3_q2F_vhi_011_cell006.2, root088_m3_q2F_vhi_011_cell007.1, root088_m3_q2F_vhi_011_cell007.2, root088_m3_q2F_vhi_011_cell008.1, root088_m3_q2F_vhi_011_cell008.2, root088_m3_q2F_vhi_011_cell009.1, root088_m3_q2F_vhi_011_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
