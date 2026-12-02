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

/-- Breakpoints of cells 600..609 of piece `vhi` (q = 2). -/
def q2F_vhi_060_b : List QF := [
  (629, 640), (2517, 2560), (1259, 1280), (2519, 2560),
  (63, 64), (2521, 2560), (1261, 1280), (2523, 2560),
  (5047, 5120), (631, 640), (5049, 5120)]

private theorem root088_m3_q2F_vhi_060_cell000 :
    qlt (629, 640) (2517, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (629, 640) (2517, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell001 :
    qlt (2517, 2560) (1259, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2517, 2560) (1259, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell002 :
    qlt (1259, 1280) (2519, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1259, 1280) (2519, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell003 :
    qlt (2519, 2560) (63, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2519, 2560) (63, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell004 :
    qlt (63, 64) (2521, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (63, 64) (2521, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell005 :
    qlt (2521, 2560) (1261, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2521, 2560) (1261, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell006 :
    qlt (1261, 1280) (2523, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1261, 1280) (2523, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell007 :
    qlt (2523, 2560) (5047, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2523, 2560) (5047, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell008 :
    qlt (5047, 5120) (631, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5047, 5120) (631, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_060_cell009 :
    qlt (631, 640) (5049, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (631, 640) (5049, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_060 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_060_b = true := by
  simp only [q2F_vhi_060_b, cellsOK, root088_m3_q2F_vhi_060_cell000.1, root088_m3_q2F_vhi_060_cell000.2, root088_m3_q2F_vhi_060_cell001.1, root088_m3_q2F_vhi_060_cell001.2, root088_m3_q2F_vhi_060_cell002.1, root088_m3_q2F_vhi_060_cell002.2, root088_m3_q2F_vhi_060_cell003.1, root088_m3_q2F_vhi_060_cell003.2, root088_m3_q2F_vhi_060_cell004.1, root088_m3_q2F_vhi_060_cell004.2, root088_m3_q2F_vhi_060_cell005.1, root088_m3_q2F_vhi_060_cell005.2, root088_m3_q2F_vhi_060_cell006.1, root088_m3_q2F_vhi_060_cell006.2, root088_m3_q2F_vhi_060_cell007.1, root088_m3_q2F_vhi_060_cell007.2, root088_m3_q2F_vhi_060_cell008.1, root088_m3_q2F_vhi_060_cell008.2, root088_m3_q2F_vhi_060_cell009.1, root088_m3_q2F_vhi_060_cell009.2, Bool.true_and]

/-- Breakpoints of cells 610..619 of piece `vhi` (q = 2). -/
def q2F_vhi_061_b : List QF := [
  (5049, 5120), (505, 512), (5051, 5120), (1263, 1280),
  (5053, 5120), (2527, 2560), (1011, 1024), (79, 80),
  (5057, 5120), (2529, 2560), (5059, 5120)]

private theorem root088_m3_q2F_vhi_061_cell000 :
    qlt (5049, 5120) (505, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5049, 5120) (505, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell001 :
    qlt (505, 512) (5051, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (505, 512) (5051, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell002 :
    qlt (5051, 5120) (1263, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5051, 5120) (1263, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell003 :
    qlt (1263, 1280) (5053, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1263, 1280) (5053, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell004 :
    qlt (5053, 5120) (2527, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5053, 5120) (2527, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell005 :
    qlt (2527, 2560) (1011, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2527, 2560) (1011, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell006 :
    qlt (1011, 1024) (79, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1011, 1024) (79, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell007 :
    qlt (79, 80) (5057, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (79, 80) (5057, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell008 :
    qlt (5057, 5120) (2529, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5057, 5120) (2529, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_061_cell009 :
    qlt (2529, 2560) (5059, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2529, 2560) (5059, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_061 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_061_b = true := by
  simp only [q2F_vhi_061_b, cellsOK, root088_m3_q2F_vhi_061_cell000.1, root088_m3_q2F_vhi_061_cell000.2, root088_m3_q2F_vhi_061_cell001.1, root088_m3_q2F_vhi_061_cell001.2, root088_m3_q2F_vhi_061_cell002.1, root088_m3_q2F_vhi_061_cell002.2, root088_m3_q2F_vhi_061_cell003.1, root088_m3_q2F_vhi_061_cell003.2, root088_m3_q2F_vhi_061_cell004.1, root088_m3_q2F_vhi_061_cell004.2, root088_m3_q2F_vhi_061_cell005.1, root088_m3_q2F_vhi_061_cell005.2, root088_m3_q2F_vhi_061_cell006.1, root088_m3_q2F_vhi_061_cell006.2, root088_m3_q2F_vhi_061_cell007.1, root088_m3_q2F_vhi_061_cell007.2, root088_m3_q2F_vhi_061_cell008.1, root088_m3_q2F_vhi_061_cell008.2, root088_m3_q2F_vhi_061_cell009.1, root088_m3_q2F_vhi_061_cell009.2, Bool.true_and]

/-- Breakpoints of cells 620..629 of piece `vhi` (q = 2). -/
def q2F_vhi_062_b : List QF := [
  (5059, 5120), (253, 256), (5061, 5120), (2531, 2560),
  (5063, 5120), (633, 640), (1013, 1024), (2533, 2560),
  (5067, 5120), (1267, 1280), (5069, 5120)]

private theorem root088_m3_q2F_vhi_062_cell000 :
    qlt (5059, 5120) (253, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5059, 5120) (253, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell001 :
    qlt (253, 256) (5061, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (253, 256) (5061, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell002 :
    qlt (5061, 5120) (2531, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5061, 5120) (2531, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell003 :
    qlt (2531, 2560) (5063, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2531, 2560) (5063, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell004 :
    qlt (5063, 5120) (633, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5063, 5120) (633, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell005 :
    qlt (633, 640) (1013, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (633, 640) (1013, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell006 :
    qlt (1013, 1024) (2533, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1013, 1024) (2533, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell007 :
    qlt (2533, 2560) (5067, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2533, 2560) (5067, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell008 :
    qlt (5067, 5120) (1267, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5067, 5120) (1267, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_062_cell009 :
    qlt (1267, 1280) (5069, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1267, 1280) (5069, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_062 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_062_b = true := by
  simp only [q2F_vhi_062_b, cellsOK, root088_m3_q2F_vhi_062_cell000.1, root088_m3_q2F_vhi_062_cell000.2, root088_m3_q2F_vhi_062_cell001.1, root088_m3_q2F_vhi_062_cell001.2, root088_m3_q2F_vhi_062_cell002.1, root088_m3_q2F_vhi_062_cell002.2, root088_m3_q2F_vhi_062_cell003.1, root088_m3_q2F_vhi_062_cell003.2, root088_m3_q2F_vhi_062_cell004.1, root088_m3_q2F_vhi_062_cell004.2, root088_m3_q2F_vhi_062_cell005.1, root088_m3_q2F_vhi_062_cell005.2, root088_m3_q2F_vhi_062_cell006.1, root088_m3_q2F_vhi_062_cell006.2, root088_m3_q2F_vhi_062_cell007.1, root088_m3_q2F_vhi_062_cell007.2, root088_m3_q2F_vhi_062_cell008.1, root088_m3_q2F_vhi_062_cell008.2, root088_m3_q2F_vhi_062_cell009.1, root088_m3_q2F_vhi_062_cell009.2, Bool.true_and]

/-- Breakpoints of cells 630..639 of piece `vhi` (q = 2). -/
def q2F_vhi_063_b : List QF := [
  (5069, 5120), (507, 512), (5071, 5120), (317, 320),
  (5073, 5120), (2537, 2560), (1015, 1024), (1269, 1280),
  (5077, 5120), (2539, 2560), (5079, 5120)]

private theorem root088_m3_q2F_vhi_063_cell000 :
    qlt (5069, 5120) (507, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5069, 5120) (507, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell001 :
    qlt (507, 512) (5071, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (507, 512) (5071, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell002 :
    qlt (5071, 5120) (317, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5071, 5120) (317, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell003 :
    qlt (317, 320) (5073, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (317, 320) (5073, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell004 :
    qlt (5073, 5120) (2537, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5073, 5120) (2537, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell005 :
    qlt (2537, 2560) (1015, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2537, 2560) (1015, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell006 :
    qlt (1015, 1024) (1269, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1015, 1024) (1269, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell007 :
    qlt (1269, 1280) (5077, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1269, 1280) (5077, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell008 :
    qlt (5077, 5120) (2539, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5077, 5120) (2539, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_063_cell009 :
    qlt (2539, 2560) (5079, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2539, 2560) (5079, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_063 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_063_b = true := by
  simp only [q2F_vhi_063_b, cellsOK, root088_m3_q2F_vhi_063_cell000.1, root088_m3_q2F_vhi_063_cell000.2, root088_m3_q2F_vhi_063_cell001.1, root088_m3_q2F_vhi_063_cell001.2, root088_m3_q2F_vhi_063_cell002.1, root088_m3_q2F_vhi_063_cell002.2, root088_m3_q2F_vhi_063_cell003.1, root088_m3_q2F_vhi_063_cell003.2, root088_m3_q2F_vhi_063_cell004.1, root088_m3_q2F_vhi_063_cell004.2, root088_m3_q2F_vhi_063_cell005.1, root088_m3_q2F_vhi_063_cell005.2, root088_m3_q2F_vhi_063_cell006.1, root088_m3_q2F_vhi_063_cell006.2, root088_m3_q2F_vhi_063_cell007.1, root088_m3_q2F_vhi_063_cell007.2, root088_m3_q2F_vhi_063_cell008.1, root088_m3_q2F_vhi_063_cell008.2, root088_m3_q2F_vhi_063_cell009.1, root088_m3_q2F_vhi_063_cell009.2, Bool.true_and]

/-- Breakpoints of cells 640..649 of piece `vhi` (q = 2). -/
def q2F_vhi_064_b : List QF := [
  (5079, 5120), (127, 128), (5081, 5120), (2541, 2560),
  (5083, 5120), (1271, 1280), (1017, 1024), (2543, 2560),
  (5087, 5120), (159, 160), (5089, 5120)]

private theorem root088_m3_q2F_vhi_064_cell000 :
    qlt (5079, 5120) (127, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5079, 5120) (127, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell001 :
    qlt (127, 128) (5081, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (127, 128) (5081, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell002 :
    qlt (5081, 5120) (2541, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5081, 5120) (2541, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell003 :
    qlt (2541, 2560) (5083, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2541, 2560) (5083, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell004 :
    qlt (5083, 5120) (1271, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5083, 5120) (1271, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell005 :
    qlt (1271, 1280) (1017, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1271, 1280) (1017, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell006 :
    qlt (1017, 1024) (2543, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1017, 1024) (2543, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell007 :
    qlt (2543, 2560) (5087, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2543, 2560) (5087, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell008 :
    qlt (5087, 5120) (159, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5087, 5120) (159, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_064_cell009 :
    qlt (159, 160) (5089, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (159, 160) (5089, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_064 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_064_b = true := by
  simp only [q2F_vhi_064_b, cellsOK, root088_m3_q2F_vhi_064_cell000.1, root088_m3_q2F_vhi_064_cell000.2, root088_m3_q2F_vhi_064_cell001.1, root088_m3_q2F_vhi_064_cell001.2, root088_m3_q2F_vhi_064_cell002.1, root088_m3_q2F_vhi_064_cell002.2, root088_m3_q2F_vhi_064_cell003.1, root088_m3_q2F_vhi_064_cell003.2, root088_m3_q2F_vhi_064_cell004.1, root088_m3_q2F_vhi_064_cell004.2, root088_m3_q2F_vhi_064_cell005.1, root088_m3_q2F_vhi_064_cell005.2, root088_m3_q2F_vhi_064_cell006.1, root088_m3_q2F_vhi_064_cell006.2, root088_m3_q2F_vhi_064_cell007.1, root088_m3_q2F_vhi_064_cell007.2, root088_m3_q2F_vhi_064_cell008.1, root088_m3_q2F_vhi_064_cell008.2, root088_m3_q2F_vhi_064_cell009.1, root088_m3_q2F_vhi_064_cell009.2, Bool.true_and]

/-- Breakpoints of cells 650..659 of piece `vhi` (q = 2). -/
def q2F_vhi_065_b : List QF := [
  (5089, 5120), (509, 512), (5091, 5120), (1273, 1280),
  (5093, 5120), (2547, 2560), (1019, 1024), (637, 640),
  (5097, 5120), (2549, 2560), (5099, 5120)]

private theorem root088_m3_q2F_vhi_065_cell000 :
    qlt (5089, 5120) (509, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5089, 5120) (509, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell001 :
    qlt (509, 512) (5091, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (509, 512) (5091, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell002 :
    qlt (5091, 5120) (1273, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5091, 5120) (1273, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell003 :
    qlt (1273, 1280) (5093, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1273, 1280) (5093, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell004 :
    qlt (5093, 5120) (2547, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5093, 5120) (2547, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell005 :
    qlt (2547, 2560) (1019, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2547, 2560) (1019, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell006 :
    qlt (1019, 1024) (637, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1019, 1024) (637, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell007 :
    qlt (637, 640) (5097, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (637, 640) (5097, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell008 :
    qlt (5097, 5120) (2549, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (5097, 5120) (2549, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_065_cell009 :
    qlt (2549, 2560) (5099, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2549, 2560) (5099, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_065 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_065_b = true := by
  simp only [q2F_vhi_065_b, cellsOK, root088_m3_q2F_vhi_065_cell000.1, root088_m3_q2F_vhi_065_cell000.2, root088_m3_q2F_vhi_065_cell001.1, root088_m3_q2F_vhi_065_cell001.2, root088_m3_q2F_vhi_065_cell002.1, root088_m3_q2F_vhi_065_cell002.2, root088_m3_q2F_vhi_065_cell003.1, root088_m3_q2F_vhi_065_cell003.2, root088_m3_q2F_vhi_065_cell004.1, root088_m3_q2F_vhi_065_cell004.2, root088_m3_q2F_vhi_065_cell005.1, root088_m3_q2F_vhi_065_cell005.2, root088_m3_q2F_vhi_065_cell006.1, root088_m3_q2F_vhi_065_cell006.2, root088_m3_q2F_vhi_065_cell007.1, root088_m3_q2F_vhi_065_cell007.2, root088_m3_q2F_vhi_065_cell008.1, root088_m3_q2F_vhi_065_cell008.2, root088_m3_q2F_vhi_065_cell009.1, root088_m3_q2F_vhi_065_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
