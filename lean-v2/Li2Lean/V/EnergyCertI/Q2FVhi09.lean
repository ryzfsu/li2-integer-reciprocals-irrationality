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

/-- Breakpoints of cells 540..549 of piece `vhi` (q = 2). -/
def q2F_vhi_054_b : List QF := [
  (77, 80), (493, 512), (1233, 1280), (2467, 2560),
  (617, 640), (2469, 2560), (247, 256), (2471, 2560),
  (309, 320), (2473, 2560), (1237, 1280)]

private theorem root088_m3_q2F_vhi_054_cell000 :
    qlt (77, 80) (493, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (77, 80) (493, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell001 :
    qlt (493, 512) (1233, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (493, 512) (1233, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell002 :
    qlt (1233, 1280) (2467, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1233, 1280) (2467, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell003 :
    qlt (2467, 2560) (617, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2467, 2560) (617, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell004 :
    qlt (617, 640) (2469, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (617, 640) (2469, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell005 :
    qlt (2469, 2560) (247, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2469, 2560) (247, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell006 :
    qlt (247, 256) (2471, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (247, 256) (2471, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell007 :
    qlt (2471, 2560) (309, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2471, 2560) (309, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell008 :
    qlt (309, 320) (2473, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (309, 320) (2473, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_054_cell009 :
    qlt (2473, 2560) (1237, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2473, 2560) (1237, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_054 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_054_b = true := by
  simp only [q2F_vhi_054_b, cellsOK, root088_m3_q2F_vhi_054_cell000.1, root088_m3_q2F_vhi_054_cell000.2, root088_m3_q2F_vhi_054_cell001.1, root088_m3_q2F_vhi_054_cell001.2, root088_m3_q2F_vhi_054_cell002.1, root088_m3_q2F_vhi_054_cell002.2, root088_m3_q2F_vhi_054_cell003.1, root088_m3_q2F_vhi_054_cell003.2, root088_m3_q2F_vhi_054_cell004.1, root088_m3_q2F_vhi_054_cell004.2, root088_m3_q2F_vhi_054_cell005.1, root088_m3_q2F_vhi_054_cell005.2, root088_m3_q2F_vhi_054_cell006.1, root088_m3_q2F_vhi_054_cell006.2, root088_m3_q2F_vhi_054_cell007.1, root088_m3_q2F_vhi_054_cell007.2, root088_m3_q2F_vhi_054_cell008.1, root088_m3_q2F_vhi_054_cell008.2, root088_m3_q2F_vhi_054_cell009.1, root088_m3_q2F_vhi_054_cell009.2, Bool.true_and]

/-- Breakpoints of cells 550..559 of piece `vhi` (q = 2). -/
def q2F_vhi_055_b : List QF := [
  (1237, 1280), (495, 512), (619, 640), (2477, 2560),
  (1239, 1280), (2479, 2560), (31, 32), (2481, 2560),
  (1241, 1280), (2483, 2560), (621, 640)]

private theorem root088_m3_q2F_vhi_055_cell000 :
    qlt (1237, 1280) (495, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1237, 1280) (495, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell001 :
    qlt (495, 512) (619, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (495, 512) (619, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell002 :
    qlt (619, 640) (2477, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (619, 640) (2477, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell003 :
    qlt (2477, 2560) (1239, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2477, 2560) (1239, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell004 :
    qlt (1239, 1280) (2479, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1239, 1280) (2479, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell005 :
    qlt (2479, 2560) (31, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2479, 2560) (31, 32)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell006 :
    qlt (31, 32) (2481, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (31, 32) (2481, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell007 :
    qlt (2481, 2560) (1241, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2481, 2560) (1241, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell008 :
    qlt (1241, 1280) (2483, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1241, 1280) (2483, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_055_cell009 :
    qlt (2483, 2560) (621, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2483, 2560) (621, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_055 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_055_b = true := by
  simp only [q2F_vhi_055_b, cellsOK, root088_m3_q2F_vhi_055_cell000.1, root088_m3_q2F_vhi_055_cell000.2, root088_m3_q2F_vhi_055_cell001.1, root088_m3_q2F_vhi_055_cell001.2, root088_m3_q2F_vhi_055_cell002.1, root088_m3_q2F_vhi_055_cell002.2, root088_m3_q2F_vhi_055_cell003.1, root088_m3_q2F_vhi_055_cell003.2, root088_m3_q2F_vhi_055_cell004.1, root088_m3_q2F_vhi_055_cell004.2, root088_m3_q2F_vhi_055_cell005.1, root088_m3_q2F_vhi_055_cell005.2, root088_m3_q2F_vhi_055_cell006.1, root088_m3_q2F_vhi_055_cell006.2, root088_m3_q2F_vhi_055_cell007.1, root088_m3_q2F_vhi_055_cell007.2, root088_m3_q2F_vhi_055_cell008.1, root088_m3_q2F_vhi_055_cell008.2, root088_m3_q2F_vhi_055_cell009.1, root088_m3_q2F_vhi_055_cell009.2, Bool.true_and]

/-- Breakpoints of cells 560..569 of piece `vhi` (q = 2). -/
def q2F_vhi_056_b : List QF := [
  (621, 640), (497, 512), (1243, 1280), (2487, 2560),
  (311, 320), (2489, 2560), (249, 256), (2491, 2560),
  (623, 640), (2493, 2560), (1247, 1280)]

private theorem root088_m3_q2F_vhi_056_cell000 :
    qlt (621, 640) (497, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (621, 640) (497, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell001 :
    qlt (497, 512) (1243, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (497, 512) (1243, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell002 :
    qlt (1243, 1280) (2487, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1243, 1280) (2487, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell003 :
    qlt (2487, 2560) (311, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2487, 2560) (311, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell004 :
    qlt (311, 320) (2489, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (311, 320) (2489, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell005 :
    qlt (2489, 2560) (249, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2489, 2560) (249, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell006 :
    qlt (249, 256) (2491, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (249, 256) (2491, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell007 :
    qlt (2491, 2560) (623, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2491, 2560) (623, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell008 :
    qlt (623, 640) (2493, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (623, 640) (2493, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_056_cell009 :
    qlt (2493, 2560) (1247, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2493, 2560) (1247, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_056 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_056_b = true := by
  simp only [q2F_vhi_056_b, cellsOK, root088_m3_q2F_vhi_056_cell000.1, root088_m3_q2F_vhi_056_cell000.2, root088_m3_q2F_vhi_056_cell001.1, root088_m3_q2F_vhi_056_cell001.2, root088_m3_q2F_vhi_056_cell002.1, root088_m3_q2F_vhi_056_cell002.2, root088_m3_q2F_vhi_056_cell003.1, root088_m3_q2F_vhi_056_cell003.2, root088_m3_q2F_vhi_056_cell004.1, root088_m3_q2F_vhi_056_cell004.2, root088_m3_q2F_vhi_056_cell005.1, root088_m3_q2F_vhi_056_cell005.2, root088_m3_q2F_vhi_056_cell006.1, root088_m3_q2F_vhi_056_cell006.2, root088_m3_q2F_vhi_056_cell007.1, root088_m3_q2F_vhi_056_cell007.2, root088_m3_q2F_vhi_056_cell008.1, root088_m3_q2F_vhi_056_cell008.2, root088_m3_q2F_vhi_056_cell009.1, root088_m3_q2F_vhi_056_cell009.2, Bool.true_and]

/-- Breakpoints of cells 570..579 of piece `vhi` (q = 2). -/
def q2F_vhi_057_b : List QF := [
  (1247, 1280), (499, 512), (39, 40), (2497, 2560),
  (1249, 1280), (2499, 2560), (125, 128), (2501, 2560),
  (1251, 1280), (2503, 2560), (313, 320)]

private theorem root088_m3_q2F_vhi_057_cell000 :
    qlt (1247, 1280) (499, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1247, 1280) (499, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell001 :
    qlt (499, 512) (39, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (499, 512) (39, 40)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell002 :
    qlt (39, 40) (2497, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (39, 40) (2497, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell003 :
    qlt (2497, 2560) (1249, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2497, 2560) (1249, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell004 :
    qlt (1249, 1280) (2499, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1249, 1280) (2499, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell005 :
    qlt (2499, 2560) (125, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2499, 2560) (125, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell006 :
    qlt (125, 128) (2501, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (125, 128) (2501, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell007 :
    qlt (2501, 2560) (1251, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2501, 2560) (1251, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell008 :
    qlt (1251, 1280) (2503, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1251, 1280) (2503, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_057_cell009 :
    qlt (2503, 2560) (313, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2503, 2560) (313, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_057 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_057_b = true := by
  simp only [q2F_vhi_057_b, cellsOK, root088_m3_q2F_vhi_057_cell000.1, root088_m3_q2F_vhi_057_cell000.2, root088_m3_q2F_vhi_057_cell001.1, root088_m3_q2F_vhi_057_cell001.2, root088_m3_q2F_vhi_057_cell002.1, root088_m3_q2F_vhi_057_cell002.2, root088_m3_q2F_vhi_057_cell003.1, root088_m3_q2F_vhi_057_cell003.2, root088_m3_q2F_vhi_057_cell004.1, root088_m3_q2F_vhi_057_cell004.2, root088_m3_q2F_vhi_057_cell005.1, root088_m3_q2F_vhi_057_cell005.2, root088_m3_q2F_vhi_057_cell006.1, root088_m3_q2F_vhi_057_cell006.2, root088_m3_q2F_vhi_057_cell007.1, root088_m3_q2F_vhi_057_cell007.2, root088_m3_q2F_vhi_057_cell008.1, root088_m3_q2F_vhi_057_cell008.2, root088_m3_q2F_vhi_057_cell009.1, root088_m3_q2F_vhi_057_cell009.2, Bool.true_and]

/-- Breakpoints of cells 580..589 of piece `vhi` (q = 2). -/
def q2F_vhi_058_b : List QF := [
  (313, 320), (501, 512), (1253, 1280), (2507, 2560),
  (627, 640), (5017, 5120), (2509, 2560), (5019, 5120),
  (251, 256), (5021, 5120), (2511, 2560)]

private theorem root088_m3_q2F_vhi_058_cell000 :
    qlt (313, 320) (501, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (313, 320) (501, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell001 :
    qlt (501, 512) (1253, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (501, 512) (1253, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell002 :
    qlt (1253, 1280) (2507, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1253, 1280) (2507, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell003 :
    qlt (2507, 2560) (627, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2507, 2560) (627, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell004 :
    qlt (627, 640) (5017, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (627, 640) (5017, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell005 :
    qlt (5017, 5120) (2509, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5017, 5120) (2509, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell006 :
    qlt (2509, 2560) (5019, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2509, 2560) (5019, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell007 :
    qlt (5019, 5120) (251, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5019, 5120) (251, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell008 :
    qlt (251, 256) (5021, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (251, 256) (5021, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_058_cell009 :
    qlt (5021, 5120) (2511, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5021, 5120) (2511, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_058 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_058_b = true := by
  simp only [q2F_vhi_058_b, cellsOK, root088_m3_q2F_vhi_058_cell000.1, root088_m3_q2F_vhi_058_cell000.2, root088_m3_q2F_vhi_058_cell001.1, root088_m3_q2F_vhi_058_cell001.2, root088_m3_q2F_vhi_058_cell002.1, root088_m3_q2F_vhi_058_cell002.2, root088_m3_q2F_vhi_058_cell003.1, root088_m3_q2F_vhi_058_cell003.2, root088_m3_q2F_vhi_058_cell004.1, root088_m3_q2F_vhi_058_cell004.2, root088_m3_q2F_vhi_058_cell005.1, root088_m3_q2F_vhi_058_cell005.2, root088_m3_q2F_vhi_058_cell006.1, root088_m3_q2F_vhi_058_cell006.2, root088_m3_q2F_vhi_058_cell007.1, root088_m3_q2F_vhi_058_cell007.2, root088_m3_q2F_vhi_058_cell008.1, root088_m3_q2F_vhi_058_cell008.2, root088_m3_q2F_vhi_058_cell009.1, root088_m3_q2F_vhi_058_cell009.2, Bool.true_and]

/-- Breakpoints of cells 590..599 of piece `vhi` (q = 2). -/
def q2F_vhi_059_b : List QF := [
  (2511, 2560), (5023, 5120), (157, 160), (1005, 1024),
  (2513, 2560), (5027, 5120), (1257, 1280), (5029, 5120),
  (503, 512), (5031, 5120), (629, 640)]

private theorem root088_m3_q2F_vhi_059_cell000 :
    qlt (2511, 2560) (5023, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2511, 2560) (5023, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell001 :
    qlt (5023, 5120) (157, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5023, 5120) (157, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell002 :
    qlt (157, 160) (1005, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (157, 160) (1005, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell003 :
    qlt (1005, 1024) (2513, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1005, 1024) (2513, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell004 :
    qlt (2513, 2560) (5027, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2513, 2560) (5027, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell005 :
    qlt (5027, 5120) (1257, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5027, 5120) (1257, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell006 :
    qlt (1257, 1280) (5029, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1257, 1280) (5029, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell007 :
    qlt (5029, 5120) (503, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5029, 5120) (503, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell008 :
    qlt (503, 512) (5031, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (503, 512) (5031, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_059_cell009 :
    qlt (5031, 5120) (629, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5031, 5120) (629, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_059 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_059_b = true := by
  simp only [q2F_vhi_059_b, cellsOK, root088_m3_q2F_vhi_059_cell000.1, root088_m3_q2F_vhi_059_cell000.2, root088_m3_q2F_vhi_059_cell001.1, root088_m3_q2F_vhi_059_cell001.2, root088_m3_q2F_vhi_059_cell002.1, root088_m3_q2F_vhi_059_cell002.2, root088_m3_q2F_vhi_059_cell003.1, root088_m3_q2F_vhi_059_cell003.2, root088_m3_q2F_vhi_059_cell004.1, root088_m3_q2F_vhi_059_cell004.2, root088_m3_q2F_vhi_059_cell005.1, root088_m3_q2F_vhi_059_cell005.2, root088_m3_q2F_vhi_059_cell006.1, root088_m3_q2F_vhi_059_cell006.2, root088_m3_q2F_vhi_059_cell007.1, root088_m3_q2F_vhi_059_cell007.2, root088_m3_q2F_vhi_059_cell008.1, root088_m3_q2F_vhi_059_cell008.2, root088_m3_q2F_vhi_059_cell009.1, root088_m3_q2F_vhi_059_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
