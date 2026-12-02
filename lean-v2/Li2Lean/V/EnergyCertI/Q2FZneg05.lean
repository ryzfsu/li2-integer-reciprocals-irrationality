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

/-- Breakpoints of cells 420..431 of piece `zneg` (q = 2). -/
def q2F_zneg_035_b : List QF := [
  (-1489, 1280), (-2971, 2560), (-741, 640), (-2957, 2560),
  (-295, 256), (-2943, 2560), (-367, 320), (-2929, 2560),
  (-1461, 1280), (-583, 512), (-727, 640), (-2901, 2560),
  (-1447, 1280)]

private theorem root088_m3_q2F_zneg_035_cell000 :
    qlt (-1489, 1280) (-2971, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1489, 1280) (-2971, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell001 :
    qlt (-2971, 2560) (-741, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2971, 2560) (-741, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell002 :
    qlt (-741, 640) (-2957, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-741, 640) (-2957, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell003 :
    qlt (-2957, 2560) (-295, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2957, 2560) (-295, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell004 :
    qlt (-295, 256) (-2943, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-295, 256) (-2943, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell005 :
    qlt (-2943, 2560) (-367, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2943, 2560) (-367, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell006 :
    qlt (-367, 320) (-2929, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-367, 320) (-2929, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell007 :
    qlt (-2929, 2560) (-1461, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2929, 2560) (-1461, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell008 :
    qlt (-1461, 1280) (-583, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1461, 1280) (-583, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell009 :
    qlt (-583, 512) (-727, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-583, 512) (-727, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell010 :
    qlt (-727, 640) (-2901, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-727, 640) (-2901, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_035_cell011 :
    qlt (-2901, 2560) (-1447, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2901, 2560) (-1447, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_035 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_035_b = true := by
  simp only [q2F_zneg_035_b, cellsOK, root088_m3_q2F_zneg_035_cell000.1, root088_m3_q2F_zneg_035_cell000.2, root088_m3_q2F_zneg_035_cell001.1, root088_m3_q2F_zneg_035_cell001.2, root088_m3_q2F_zneg_035_cell002.1, root088_m3_q2F_zneg_035_cell002.2, root088_m3_q2F_zneg_035_cell003.1, root088_m3_q2F_zneg_035_cell003.2, root088_m3_q2F_zneg_035_cell004.1, root088_m3_q2F_zneg_035_cell004.2, root088_m3_q2F_zneg_035_cell005.1, root088_m3_q2F_zneg_035_cell005.2, root088_m3_q2F_zneg_035_cell006.1, root088_m3_q2F_zneg_035_cell006.2, root088_m3_q2F_zneg_035_cell007.1, root088_m3_q2F_zneg_035_cell007.2, root088_m3_q2F_zneg_035_cell008.1, root088_m3_q2F_zneg_035_cell008.2, root088_m3_q2F_zneg_035_cell009.1, root088_m3_q2F_zneg_035_cell009.2, root088_m3_q2F_zneg_035_cell010.1, root088_m3_q2F_zneg_035_cell010.2, root088_m3_q2F_zneg_035_cell011.1, root088_m3_q2F_zneg_035_cell011.2, Bool.true_and]

/-- Breakpoints of cells 432..443 of piece `zneg` (q = 2). -/
def q2F_zneg_036_b : List QF := [
  (-1447, 1280), (-2887, 2560), (-9, 8), (-2873, 2560),
  (-1433, 1280), (-2859, 2560), (-713, 640), (-569, 512),
  (-1419, 1280), (-2831, 2560), (-353, 320), (-2817, 2560),
  (-281, 256)]

private theorem root088_m3_q2F_zneg_036_cell000 :
    qlt (-1447, 1280) (-2887, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1447, 1280) (-2887, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell001 :
    qlt (-2887, 2560) (-9, 8) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2887, 2560) (-9, 8)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell002 :
    qlt (-9, 8) (-2873, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9, 8) (-2873, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell003 :
    qlt (-2873, 2560) (-1433, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2873, 2560) (-1433, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell004 :
    qlt (-1433, 1280) (-2859, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1433, 1280) (-2859, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell005 :
    qlt (-2859, 2560) (-713, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2859, 2560) (-713, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell006 :
    qlt (-713, 640) (-569, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-713, 640) (-569, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell007 :
    qlt (-569, 512) (-1419, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-569, 512) (-1419, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell008 :
    qlt (-1419, 1280) (-2831, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1419, 1280) (-2831, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell009 :
    qlt (-2831, 2560) (-353, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2831, 2560) (-353, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell010 :
    qlt (-353, 320) (-2817, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-353, 320) (-2817, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_036_cell011 :
    qlt (-2817, 2560) (-281, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2817, 2560) (-281, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_036 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_036_b = true := by
  simp only [q2F_zneg_036_b, cellsOK, root088_m3_q2F_zneg_036_cell000.1, root088_m3_q2F_zneg_036_cell000.2, root088_m3_q2F_zneg_036_cell001.1, root088_m3_q2F_zneg_036_cell001.2, root088_m3_q2F_zneg_036_cell002.1, root088_m3_q2F_zneg_036_cell002.2, root088_m3_q2F_zneg_036_cell003.1, root088_m3_q2F_zneg_036_cell003.2, root088_m3_q2F_zneg_036_cell004.1, root088_m3_q2F_zneg_036_cell004.2, root088_m3_q2F_zneg_036_cell005.1, root088_m3_q2F_zneg_036_cell005.2, root088_m3_q2F_zneg_036_cell006.1, root088_m3_q2F_zneg_036_cell006.2, root088_m3_q2F_zneg_036_cell007.1, root088_m3_q2F_zneg_036_cell007.2, root088_m3_q2F_zneg_036_cell008.1, root088_m3_q2F_zneg_036_cell008.2, root088_m3_q2F_zneg_036_cell009.1, root088_m3_q2F_zneg_036_cell009.2, root088_m3_q2F_zneg_036_cell010.1, root088_m3_q2F_zneg_036_cell010.2, root088_m3_q2F_zneg_036_cell011.1, root088_m3_q2F_zneg_036_cell011.2, Bool.true_and]

/-- Breakpoints of cells 444..455 of piece `zneg` (q = 2). -/
def q2F_zneg_037_b : List QF := [
  (-281, 256), (-2803, 2560), (-699, 640), (-2789, 2560),
  (-1391, 1280), (-555, 512), (-173, 160), (-2761, 2560),
  (-1377, 1280), (-2747, 2560), (-137, 128), (-2733, 2560),
  (-1363, 1280)]

private theorem root088_m3_q2F_zneg_037_cell000 :
    qlt (-281, 256) (-2803, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-281, 256) (-2803, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell001 :
    qlt (-2803, 2560) (-699, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2803, 2560) (-699, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell002 :
    qlt (-699, 640) (-2789, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-699, 640) (-2789, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell003 :
    qlt (-2789, 2560) (-1391, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2789, 2560) (-1391, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell004 :
    qlt (-1391, 1280) (-555, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1391, 1280) (-555, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell005 :
    qlt (-555, 512) (-173, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-555, 512) (-173, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell006 :
    qlt (-173, 160) (-2761, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-173, 160) (-2761, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell007 :
    qlt (-2761, 2560) (-1377, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2761, 2560) (-1377, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell008 :
    qlt (-1377, 1280) (-2747, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1377, 1280) (-2747, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell009 :
    qlt (-2747, 2560) (-137, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2747, 2560) (-137, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell010 :
    qlt (-137, 128) (-2733, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-137, 128) (-2733, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_037_cell011 :
    qlt (-2733, 2560) (-1363, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2733, 2560) (-1363, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_037 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_037_b = true := by
  simp only [q2F_zneg_037_b, cellsOK, root088_m3_q2F_zneg_037_cell000.1, root088_m3_q2F_zneg_037_cell000.2, root088_m3_q2F_zneg_037_cell001.1, root088_m3_q2F_zneg_037_cell001.2, root088_m3_q2F_zneg_037_cell002.1, root088_m3_q2F_zneg_037_cell002.2, root088_m3_q2F_zneg_037_cell003.1, root088_m3_q2F_zneg_037_cell003.2, root088_m3_q2F_zneg_037_cell004.1, root088_m3_q2F_zneg_037_cell004.2, root088_m3_q2F_zneg_037_cell005.1, root088_m3_q2F_zneg_037_cell005.2, root088_m3_q2F_zneg_037_cell006.1, root088_m3_q2F_zneg_037_cell006.2, root088_m3_q2F_zneg_037_cell007.1, root088_m3_q2F_zneg_037_cell007.2, root088_m3_q2F_zneg_037_cell008.1, root088_m3_q2F_zneg_037_cell008.2, root088_m3_q2F_zneg_037_cell009.1, root088_m3_q2F_zneg_037_cell009.2, root088_m3_q2F_zneg_037_cell010.1, root088_m3_q2F_zneg_037_cell010.2, root088_m3_q2F_zneg_037_cell011.1, root088_m3_q2F_zneg_037_cell011.2, Bool.true_and]

/-- Breakpoints of cells 456..467 of piece `zneg` (q = 2). -/
def q2F_zneg_038_b : List QF := [
  (-1363, 1280), (-2719, 2560), (-339, 320), (-541, 512),
  (-1349, 1280), (-2691, 2560), (-671, 640), (-2677, 2560),
  (-267, 256), (-2663, 2560), (-83, 80), (-2649, 2560),
  (-1321, 1280)]

private theorem root088_m3_q2F_zneg_038_cell000 :
    qlt (-1363, 1280) (-2719, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1363, 1280) (-2719, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell001 :
    qlt (-2719, 2560) (-339, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2719, 2560) (-339, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell002 :
    qlt (-339, 320) (-541, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-339, 320) (-541, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell003 :
    qlt (-541, 512) (-1349, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-541, 512) (-1349, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell004 :
    qlt (-1349, 1280) (-2691, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1349, 1280) (-2691, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell005 :
    qlt (-2691, 2560) (-671, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2691, 2560) (-671, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell006 :
    qlt (-671, 640) (-2677, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-671, 640) (-2677, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell007 :
    qlt (-2677, 2560) (-267, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2677, 2560) (-267, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell008 :
    qlt (-267, 256) (-2663, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-267, 256) (-2663, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell009 :
    qlt (-2663, 2560) (-83, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2663, 2560) (-83, 80)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell010 :
    qlt (-83, 80) (-2649, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-83, 80) (-2649, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_038_cell011 :
    qlt (-2649, 2560) (-1321, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2649, 2560) (-1321, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_038 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_038_b = true := by
  simp only [q2F_zneg_038_b, cellsOK, root088_m3_q2F_zneg_038_cell000.1, root088_m3_q2F_zneg_038_cell000.2, root088_m3_q2F_zneg_038_cell001.1, root088_m3_q2F_zneg_038_cell001.2, root088_m3_q2F_zneg_038_cell002.1, root088_m3_q2F_zneg_038_cell002.2, root088_m3_q2F_zneg_038_cell003.1, root088_m3_q2F_zneg_038_cell003.2, root088_m3_q2F_zneg_038_cell004.1, root088_m3_q2F_zneg_038_cell004.2, root088_m3_q2F_zneg_038_cell005.1, root088_m3_q2F_zneg_038_cell005.2, root088_m3_q2F_zneg_038_cell006.1, root088_m3_q2F_zneg_038_cell006.2, root088_m3_q2F_zneg_038_cell007.1, root088_m3_q2F_zneg_038_cell007.2, root088_m3_q2F_zneg_038_cell008.1, root088_m3_q2F_zneg_038_cell008.2, root088_m3_q2F_zneg_038_cell009.1, root088_m3_q2F_zneg_038_cell009.2, root088_m3_q2F_zneg_038_cell010.1, root088_m3_q2F_zneg_038_cell010.2, root088_m3_q2F_zneg_038_cell011.1, root088_m3_q2F_zneg_038_cell011.2, Bool.true_and]

/-- Breakpoints of cells 468..479 of piece `zneg` (q = 2). -/
def q2F_zneg_039_b : List QF := [
  (-1321, 1280), (-527, 512), (-657, 640), (-2621, 2560),
  (-1307, 1280), (-2607, 2560), (-65, 64), (-2593, 2560),
  (-1293, 1280), (-2579, 2560), (-643, 640), (-513, 512),
  (-1279, 1280)]

private theorem root088_m3_q2F_zneg_039_cell000 :
    qlt (-1321, 1280) (-527, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1321, 1280) (-527, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell001 :
    qlt (-527, 512) (-657, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-527, 512) (-657, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell002 :
    qlt (-657, 640) (-2621, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-657, 640) (-2621, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell003 :
    qlt (-2621, 2560) (-1307, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2621, 2560) (-1307, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell004 :
    qlt (-1307, 1280) (-2607, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1307, 1280) (-2607, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell005 :
    qlt (-2607, 2560) (-65, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2607, 2560) (-65, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell006 :
    qlt (-65, 64) (-2593, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-65, 64) (-2593, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell007 :
    qlt (-2593, 2560) (-1293, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2593, 2560) (-1293, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell008 :
    qlt (-1293, 1280) (-2579, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1293, 1280) (-2579, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell009 :
    qlt (-2579, 2560) (-643, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2579, 2560) (-643, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell010 :
    qlt (-643, 640) (-513, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-643, 640) (-513, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_039_cell011 :
    qlt (-513, 512) (-1279, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-513, 512) (-1279, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_039 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_039_b = true := by
  simp only [q2F_zneg_039_b, cellsOK, root088_m3_q2F_zneg_039_cell000.1, root088_m3_q2F_zneg_039_cell000.2, root088_m3_q2F_zneg_039_cell001.1, root088_m3_q2F_zneg_039_cell001.2, root088_m3_q2F_zneg_039_cell002.1, root088_m3_q2F_zneg_039_cell002.2, root088_m3_q2F_zneg_039_cell003.1, root088_m3_q2F_zneg_039_cell003.2, root088_m3_q2F_zneg_039_cell004.1, root088_m3_q2F_zneg_039_cell004.2, root088_m3_q2F_zneg_039_cell005.1, root088_m3_q2F_zneg_039_cell005.2, root088_m3_q2F_zneg_039_cell006.1, root088_m3_q2F_zneg_039_cell006.2, root088_m3_q2F_zneg_039_cell007.1, root088_m3_q2F_zneg_039_cell007.2, root088_m3_q2F_zneg_039_cell008.1, root088_m3_q2F_zneg_039_cell008.2, root088_m3_q2F_zneg_039_cell009.1, root088_m3_q2F_zneg_039_cell009.2, root088_m3_q2F_zneg_039_cell010.1, root088_m3_q2F_zneg_039_cell010.2, root088_m3_q2F_zneg_039_cell011.1, root088_m3_q2F_zneg_039_cell011.2, Bool.true_and]

/-- Breakpoints of cells 480..491 of piece `zneg` (q = 2). -/
def q2F_zneg_040_b : List QF := [
  (-1279, 1280), (-2551, 2560), (-159, 160), (-2537, 2560),
  (-253, 256), (-2523, 2560), (-629, 640), (-2509, 2560),
  (-1251, 1280), (-499, 512), (-311, 320), (-2481, 2560),
  (-1237, 1280)]

private theorem root088_m3_q2F_zneg_040_cell000 :
    qlt (-1279, 1280) (-2551, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1279, 1280) (-2551, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell001 :
    qlt (-2551, 2560) (-159, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2551, 2560) (-159, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell002 :
    qlt (-159, 160) (-2537, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-159, 160) (-2537, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell003 :
    qlt (-2537, 2560) (-253, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2537, 2560) (-253, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell004 :
    qlt (-253, 256) (-2523, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-253, 256) (-2523, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell005 :
    qlt (-2523, 2560) (-629, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2523, 2560) (-629, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell006 :
    qlt (-629, 640) (-2509, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-629, 640) (-2509, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell007 :
    qlt (-2509, 2560) (-1251, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2509, 2560) (-1251, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell008 :
    qlt (-1251, 1280) (-499, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1251, 1280) (-499, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell009 :
    qlt (-499, 512) (-311, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-499, 512) (-311, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell010 :
    qlt (-311, 320) (-2481, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-311, 320) (-2481, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_040_cell011 :
    qlt (-2481, 2560) (-1237, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2481, 2560) (-1237, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_040 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_040_b = true := by
  simp only [q2F_zneg_040_b, cellsOK, root088_m3_q2F_zneg_040_cell000.1, root088_m3_q2F_zneg_040_cell000.2, root088_m3_q2F_zneg_040_cell001.1, root088_m3_q2F_zneg_040_cell001.2, root088_m3_q2F_zneg_040_cell002.1, root088_m3_q2F_zneg_040_cell002.2, root088_m3_q2F_zneg_040_cell003.1, root088_m3_q2F_zneg_040_cell003.2, root088_m3_q2F_zneg_040_cell004.1, root088_m3_q2F_zneg_040_cell004.2, root088_m3_q2F_zneg_040_cell005.1, root088_m3_q2F_zneg_040_cell005.2, root088_m3_q2F_zneg_040_cell006.1, root088_m3_q2F_zneg_040_cell006.2, root088_m3_q2F_zneg_040_cell007.1, root088_m3_q2F_zneg_040_cell007.2, root088_m3_q2F_zneg_040_cell008.1, root088_m3_q2F_zneg_040_cell008.2, root088_m3_q2F_zneg_040_cell009.1, root088_m3_q2F_zneg_040_cell009.2, root088_m3_q2F_zneg_040_cell010.1, root088_m3_q2F_zneg_040_cell010.2, root088_m3_q2F_zneg_040_cell011.1, root088_m3_q2F_zneg_040_cell011.2, Bool.true_and]

/-- Breakpoints of cells 492..503 of piece `zneg` (q = 2). -/
def q2F_zneg_041_b : List QF := [
  (-1237, 1280), (-2467, 2560), (-123, 128), (-2453, 2560),
  (-1223, 1280), (-2439, 2560), (-19, 20), (-485, 512),
  (-1209, 1280), (-2411, 2560), (-601, 640), (-2397, 2560),
  (-239, 256)]

private theorem root088_m3_q2F_zneg_041_cell000 :
    qlt (-1237, 1280) (-2467, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1237, 1280) (-2467, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell001 :
    qlt (-2467, 2560) (-123, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2467, 2560) (-123, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell002 :
    qlt (-123, 128) (-2453, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-123, 128) (-2453, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell003 :
    qlt (-2453, 2560) (-1223, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2453, 2560) (-1223, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell004 :
    qlt (-1223, 1280) (-2439, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1223, 1280) (-2439, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell005 :
    qlt (-2439, 2560) (-19, 20) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2439, 2560) (-19, 20)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell006 :
    qlt (-19, 20) (-485, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-19, 20) (-485, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell007 :
    qlt (-485, 512) (-1209, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-485, 512) (-1209, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell008 :
    qlt (-1209, 1280) (-2411, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1209, 1280) (-2411, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell009 :
    qlt (-2411, 2560) (-601, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2411, 2560) (-601, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell010 :
    qlt (-601, 640) (-2397, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-601, 640) (-2397, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_041_cell011 :
    qlt (-2397, 2560) (-239, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2397, 2560) (-239, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_041 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_041_b = true := by
  simp only [q2F_zneg_041_b, cellsOK, root088_m3_q2F_zneg_041_cell000.1, root088_m3_q2F_zneg_041_cell000.2, root088_m3_q2F_zneg_041_cell001.1, root088_m3_q2F_zneg_041_cell001.2, root088_m3_q2F_zneg_041_cell002.1, root088_m3_q2F_zneg_041_cell002.2, root088_m3_q2F_zneg_041_cell003.1, root088_m3_q2F_zneg_041_cell003.2, root088_m3_q2F_zneg_041_cell004.1, root088_m3_q2F_zneg_041_cell004.2, root088_m3_q2F_zneg_041_cell005.1, root088_m3_q2F_zneg_041_cell005.2, root088_m3_q2F_zneg_041_cell006.1, root088_m3_q2F_zneg_041_cell006.2, root088_m3_q2F_zneg_041_cell007.1, root088_m3_q2F_zneg_041_cell007.2, root088_m3_q2F_zneg_041_cell008.1, root088_m3_q2F_zneg_041_cell008.2, root088_m3_q2F_zneg_041_cell009.1, root088_m3_q2F_zneg_041_cell009.2, root088_m3_q2F_zneg_041_cell010.1, root088_m3_q2F_zneg_041_cell010.2, root088_m3_q2F_zneg_041_cell011.1, root088_m3_q2F_zneg_041_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
