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

/-- Breakpoints of cells 560..569 of piece `vhi` (q = 4). -/
def q4F_vhi_056_b : List QF := [
  (499, 512), (39, 40), (2497, 2560), (1249, 1280),
  (2499, 2560), (125, 128), (2501, 2560), (1251, 1280),
  (2503, 2560), (313, 320), (501, 512)]

private theorem root088_m3_q4F_vhi_056_cell000 :
    qlt (499, 512) (39, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (499, 512) (39, 40)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell001 :
    qlt (39, 40) (2497, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (39, 40) (2497, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell002 :
    qlt (2497, 2560) (1249, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2497, 2560) (1249, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell003 :
    qlt (1249, 1280) (2499, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1249, 1280) (2499, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell004 :
    qlt (2499, 2560) (125, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2499, 2560) (125, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell005 :
    qlt (125, 128) (2501, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (125, 128) (2501, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell006 :
    qlt (2501, 2560) (1251, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2501, 2560) (1251, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell007 :
    qlt (1251, 1280) (2503, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1251, 1280) (2503, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell008 :
    qlt (2503, 2560) (313, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2503, 2560) (313, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_056_cell009 :
    qlt (313, 320) (501, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (313, 320) (501, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_056 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_056_b = true := by
  simp only [q4F_vhi_056_b, cellsOK, root088_m3_q4F_vhi_056_cell000.1, root088_m3_q4F_vhi_056_cell000.2, root088_m3_q4F_vhi_056_cell001.1, root088_m3_q4F_vhi_056_cell001.2, root088_m3_q4F_vhi_056_cell002.1, root088_m3_q4F_vhi_056_cell002.2, root088_m3_q4F_vhi_056_cell003.1, root088_m3_q4F_vhi_056_cell003.2, root088_m3_q4F_vhi_056_cell004.1, root088_m3_q4F_vhi_056_cell004.2, root088_m3_q4F_vhi_056_cell005.1, root088_m3_q4F_vhi_056_cell005.2, root088_m3_q4F_vhi_056_cell006.1, root088_m3_q4F_vhi_056_cell006.2, root088_m3_q4F_vhi_056_cell007.1, root088_m3_q4F_vhi_056_cell007.2, root088_m3_q4F_vhi_056_cell008.1, root088_m3_q4F_vhi_056_cell008.2, root088_m3_q4F_vhi_056_cell009.1, root088_m3_q4F_vhi_056_cell009.2, Bool.true_and]

/-- Breakpoints of cells 570..579 of piece `vhi` (q = 4). -/
def q4F_vhi_057_b : List QF := [
  (501, 512), (1253, 1280), (2507, 2560), (627, 640),
  (2509, 2560), (5019, 5120), (251, 256), (5021, 5120),
  (2511, 2560), (5023, 5120), (157, 160)]

private theorem root088_m3_q4F_vhi_057_cell000 :
    qlt (501, 512) (1253, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (501, 512) (1253, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell001 :
    qlt (1253, 1280) (2507, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1253, 1280) (2507, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell002 :
    qlt (2507, 2560) (627, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2507, 2560) (627, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell003 :
    qlt (627, 640) (2509, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (627, 640) (2509, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell004 :
    qlt (2509, 2560) (5019, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2509, 2560) (5019, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell005 :
    qlt (5019, 5120) (251, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5019, 5120) (251, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell006 :
    qlt (251, 256) (5021, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (251, 256) (5021, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell007 :
    qlt (5021, 5120) (2511, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5021, 5120) (2511, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell008 :
    qlt (2511, 2560) (5023, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2511, 2560) (5023, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_057_cell009 :
    qlt (5023, 5120) (157, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5023, 5120) (157, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_057 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_057_b = true := by
  simp only [q4F_vhi_057_b, cellsOK, root088_m3_q4F_vhi_057_cell000.1, root088_m3_q4F_vhi_057_cell000.2, root088_m3_q4F_vhi_057_cell001.1, root088_m3_q4F_vhi_057_cell001.2, root088_m3_q4F_vhi_057_cell002.1, root088_m3_q4F_vhi_057_cell002.2, root088_m3_q4F_vhi_057_cell003.1, root088_m3_q4F_vhi_057_cell003.2, root088_m3_q4F_vhi_057_cell004.1, root088_m3_q4F_vhi_057_cell004.2, root088_m3_q4F_vhi_057_cell005.1, root088_m3_q4F_vhi_057_cell005.2, root088_m3_q4F_vhi_057_cell006.1, root088_m3_q4F_vhi_057_cell006.2, root088_m3_q4F_vhi_057_cell007.1, root088_m3_q4F_vhi_057_cell007.2, root088_m3_q4F_vhi_057_cell008.1, root088_m3_q4F_vhi_057_cell008.2, root088_m3_q4F_vhi_057_cell009.1, root088_m3_q4F_vhi_057_cell009.2, Bool.true_and]

/-- Breakpoints of cells 580..589 of piece `vhi` (q = 4). -/
def q4F_vhi_058_b : List QF := [
  (157, 160), (1005, 1024), (2513, 2560), (5027, 5120),
  (1257, 1280), (5029, 5120), (503, 512), (5031, 5120),
  (629, 640), (2517, 2560), (1259, 1280)]

private theorem root088_m3_q4F_vhi_058_cell000 :
    qlt (157, 160) (1005, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (157, 160) (1005, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell001 :
    qlt (1005, 1024) (2513, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1005, 1024) (2513, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell002 :
    qlt (2513, 2560) (5027, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2513, 2560) (5027, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell003 :
    qlt (5027, 5120) (1257, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5027, 5120) (1257, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell004 :
    qlt (1257, 1280) (5029, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1257, 1280) (5029, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell005 :
    qlt (5029, 5120) (503, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5029, 5120) (503, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell006 :
    qlt (503, 512) (5031, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (503, 512) (5031, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell007 :
    qlt (5031, 5120) (629, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5031, 5120) (629, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell008 :
    qlt (629, 640) (2517, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (629, 640) (2517, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_058_cell009 :
    qlt (2517, 2560) (1259, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2517, 2560) (1259, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_058 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_058_b = true := by
  simp only [q4F_vhi_058_b, cellsOK, root088_m3_q4F_vhi_058_cell000.1, root088_m3_q4F_vhi_058_cell000.2, root088_m3_q4F_vhi_058_cell001.1, root088_m3_q4F_vhi_058_cell001.2, root088_m3_q4F_vhi_058_cell002.1, root088_m3_q4F_vhi_058_cell002.2, root088_m3_q4F_vhi_058_cell003.1, root088_m3_q4F_vhi_058_cell003.2, root088_m3_q4F_vhi_058_cell004.1, root088_m3_q4F_vhi_058_cell004.2, root088_m3_q4F_vhi_058_cell005.1, root088_m3_q4F_vhi_058_cell005.2, root088_m3_q4F_vhi_058_cell006.1, root088_m3_q4F_vhi_058_cell006.2, root088_m3_q4F_vhi_058_cell007.1, root088_m3_q4F_vhi_058_cell007.2, root088_m3_q4F_vhi_058_cell008.1, root088_m3_q4F_vhi_058_cell008.2, root088_m3_q4F_vhi_058_cell009.1, root088_m3_q4F_vhi_058_cell009.2, Bool.true_and]

/-- Breakpoints of cells 590..599 of piece `vhi` (q = 4). -/
def q4F_vhi_059_b : List QF := [
  (1259, 1280), (2519, 2560), (63, 64), (2521, 2560),
  (1261, 1280), (2523, 2560), (631, 640), (5049, 5120),
  (505, 512), (5051, 5120), (1263, 1280)]

private theorem root088_m3_q4F_vhi_059_cell000 :
    qlt (1259, 1280) (2519, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1259, 1280) (2519, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell001 :
    qlt (2519, 2560) (63, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2519, 2560) (63, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell002 :
    qlt (63, 64) (2521, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (63, 64) (2521, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell003 :
    qlt (2521, 2560) (1261, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2521, 2560) (1261, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell004 :
    qlt (1261, 1280) (2523, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1261, 1280) (2523, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell005 :
    qlt (2523, 2560) (631, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2523, 2560) (631, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell006 :
    qlt (631, 640) (5049, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (631, 640) (5049, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell007 :
    qlt (5049, 5120) (505, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5049, 5120) (505, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell008 :
    qlt (505, 512) (5051, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (505, 512) (5051, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_059_cell009 :
    qlt (5051, 5120) (1263, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5051, 5120) (1263, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_059 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_059_b = true := by
  simp only [q4F_vhi_059_b, cellsOK, root088_m3_q4F_vhi_059_cell000.1, root088_m3_q4F_vhi_059_cell000.2, root088_m3_q4F_vhi_059_cell001.1, root088_m3_q4F_vhi_059_cell001.2, root088_m3_q4F_vhi_059_cell002.1, root088_m3_q4F_vhi_059_cell002.2, root088_m3_q4F_vhi_059_cell003.1, root088_m3_q4F_vhi_059_cell003.2, root088_m3_q4F_vhi_059_cell004.1, root088_m3_q4F_vhi_059_cell004.2, root088_m3_q4F_vhi_059_cell005.1, root088_m3_q4F_vhi_059_cell005.2, root088_m3_q4F_vhi_059_cell006.1, root088_m3_q4F_vhi_059_cell006.2, root088_m3_q4F_vhi_059_cell007.1, root088_m3_q4F_vhi_059_cell007.2, root088_m3_q4F_vhi_059_cell008.1, root088_m3_q4F_vhi_059_cell008.2, root088_m3_q4F_vhi_059_cell009.1, root088_m3_q4F_vhi_059_cell009.2, Bool.true_and]

/-- Breakpoints of cells 600..609 of piece `vhi` (q = 4). -/
def q4F_vhi_060_b : List QF := [
  (1263, 1280), (5053, 5120), (2527, 2560), (1011, 1024),
  (79, 80), (5057, 5120), (2529, 2560), (5059, 5120),
  (253, 256), (5061, 5120), (2531, 2560)]

private theorem root088_m3_q4F_vhi_060_cell000 :
    qlt (1263, 1280) (5053, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1263, 1280) (5053, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell001 :
    qlt (5053, 5120) (2527, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5053, 5120) (2527, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell002 :
    qlt (2527, 2560) (1011, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2527, 2560) (1011, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell003 :
    qlt (1011, 1024) (79, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1011, 1024) (79, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell004 :
    qlt (79, 80) (5057, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (79, 80) (5057, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell005 :
    qlt (5057, 5120) (2529, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5057, 5120) (2529, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell006 :
    qlt (2529, 2560) (5059, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2529, 2560) (5059, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell007 :
    qlt (5059, 5120) (253, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5059, 5120) (253, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell008 :
    qlt (253, 256) (5061, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (253, 256) (5061, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_060_cell009 :
    qlt (5061, 5120) (2531, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5061, 5120) (2531, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_060 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_060_b = true := by
  simp only [q4F_vhi_060_b, cellsOK, root088_m3_q4F_vhi_060_cell000.1, root088_m3_q4F_vhi_060_cell000.2, root088_m3_q4F_vhi_060_cell001.1, root088_m3_q4F_vhi_060_cell001.2, root088_m3_q4F_vhi_060_cell002.1, root088_m3_q4F_vhi_060_cell002.2, root088_m3_q4F_vhi_060_cell003.1, root088_m3_q4F_vhi_060_cell003.2, root088_m3_q4F_vhi_060_cell004.1, root088_m3_q4F_vhi_060_cell004.2, root088_m3_q4F_vhi_060_cell005.1, root088_m3_q4F_vhi_060_cell005.2, root088_m3_q4F_vhi_060_cell006.1, root088_m3_q4F_vhi_060_cell006.2, root088_m3_q4F_vhi_060_cell007.1, root088_m3_q4F_vhi_060_cell007.2, root088_m3_q4F_vhi_060_cell008.1, root088_m3_q4F_vhi_060_cell008.2, root088_m3_q4F_vhi_060_cell009.1, root088_m3_q4F_vhi_060_cell009.2, Bool.true_and]

/-- Breakpoints of cells 610..619 of piece `vhi` (q = 4). -/
def q4F_vhi_061_b : List QF := [
  (2531, 2560), (5063, 5120), (633, 640), (1013, 1024),
  (2533, 2560), (5067, 5120), (1267, 1280), (5069, 5120),
  (507, 512), (5071, 5120), (317, 320)]

private theorem root088_m3_q4F_vhi_061_cell000 :
    qlt (2531, 2560) (5063, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2531, 2560) (5063, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell001 :
    qlt (5063, 5120) (633, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5063, 5120) (633, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell002 :
    qlt (633, 640) (1013, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (633, 640) (1013, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell003 :
    qlt (1013, 1024) (2533, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1013, 1024) (2533, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell004 :
    qlt (2533, 2560) (5067, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2533, 2560) (5067, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell005 :
    qlt (5067, 5120) (1267, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5067, 5120) (1267, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell006 :
    qlt (1267, 1280) (5069, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1267, 1280) (5069, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell007 :
    qlt (5069, 5120) (507, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5069, 5120) (507, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell008 :
    qlt (507, 512) (5071, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (507, 512) (5071, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_061_cell009 :
    qlt (5071, 5120) (317, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5071, 5120) (317, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_061 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_061_b = true := by
  simp only [q4F_vhi_061_b, cellsOK, root088_m3_q4F_vhi_061_cell000.1, root088_m3_q4F_vhi_061_cell000.2, root088_m3_q4F_vhi_061_cell001.1, root088_m3_q4F_vhi_061_cell001.2, root088_m3_q4F_vhi_061_cell002.1, root088_m3_q4F_vhi_061_cell002.2, root088_m3_q4F_vhi_061_cell003.1, root088_m3_q4F_vhi_061_cell003.2, root088_m3_q4F_vhi_061_cell004.1, root088_m3_q4F_vhi_061_cell004.2, root088_m3_q4F_vhi_061_cell005.1, root088_m3_q4F_vhi_061_cell005.2, root088_m3_q4F_vhi_061_cell006.1, root088_m3_q4F_vhi_061_cell006.2, root088_m3_q4F_vhi_061_cell007.1, root088_m3_q4F_vhi_061_cell007.2, root088_m3_q4F_vhi_061_cell008.1, root088_m3_q4F_vhi_061_cell008.2, root088_m3_q4F_vhi_061_cell009.1, root088_m3_q4F_vhi_061_cell009.2, Bool.true_and]

/-- Breakpoints of cells 620..629 of piece `vhi` (q = 4). -/
def q4F_vhi_062_b : List QF := [
  (317, 320), (5073, 5120), (2537, 2560), (1015, 1024),
  (1269, 1280), (5077, 5120), (2539, 2560), (5079, 5120),
  (127, 128), (5081, 5120), (2541, 2560)]

private theorem root088_m3_q4F_vhi_062_cell000 :
    qlt (317, 320) (5073, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (317, 320) (5073, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell001 :
    qlt (5073, 5120) (2537, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5073, 5120) (2537, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell002 :
    qlt (2537, 2560) (1015, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2537, 2560) (1015, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell003 :
    qlt (1015, 1024) (1269, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1015, 1024) (1269, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell004 :
    qlt (1269, 1280) (5077, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1269, 1280) (5077, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell005 :
    qlt (5077, 5120) (2539, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5077, 5120) (2539, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell006 :
    qlt (2539, 2560) (5079, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2539, 2560) (5079, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell007 :
    qlt (5079, 5120) (127, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5079, 5120) (127, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell008 :
    qlt (127, 128) (5081, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (127, 128) (5081, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_062_cell009 :
    qlt (5081, 5120) (2541, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5081, 5120) (2541, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_062 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_062_b = true := by
  simp only [q4F_vhi_062_b, cellsOK, root088_m3_q4F_vhi_062_cell000.1, root088_m3_q4F_vhi_062_cell000.2, root088_m3_q4F_vhi_062_cell001.1, root088_m3_q4F_vhi_062_cell001.2, root088_m3_q4F_vhi_062_cell002.1, root088_m3_q4F_vhi_062_cell002.2, root088_m3_q4F_vhi_062_cell003.1, root088_m3_q4F_vhi_062_cell003.2, root088_m3_q4F_vhi_062_cell004.1, root088_m3_q4F_vhi_062_cell004.2, root088_m3_q4F_vhi_062_cell005.1, root088_m3_q4F_vhi_062_cell005.2, root088_m3_q4F_vhi_062_cell006.1, root088_m3_q4F_vhi_062_cell006.2, root088_m3_q4F_vhi_062_cell007.1, root088_m3_q4F_vhi_062_cell007.2, root088_m3_q4F_vhi_062_cell008.1, root088_m3_q4F_vhi_062_cell008.2, root088_m3_q4F_vhi_062_cell009.1, root088_m3_q4F_vhi_062_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
