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

/-- Breakpoints of cells 84..95 of piece `zneg` (q = 2). -/
def q2F_zneg_007_b : List QF := [
  (-2469, 1280), (-9869, 5120), (-4931, 2560), (-1971, 1024),
  (-1231, 640), (-9841, 5120), (-4917, 2560), (-9827, 5120),
  (-491, 256), (-9813, 5120), (-4903, 2560), (-9799, 5120),
  (-153, 80)]

private theorem root088_m3_q2F_zneg_007_cell000 :
    qlt (-2469, 1280) (-9869, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2469, 1280) (-9869, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell001 :
    qlt (-9869, 5120) (-4931, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9869, 5120) (-4931, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell002 :
    qlt (-4931, 2560) (-1971, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4931, 2560) (-1971, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell003 :
    qlt (-1971, 1024) (-1231, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1971, 1024) (-1231, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell004 :
    qlt (-1231, 640) (-9841, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1231, 640) (-9841, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell005 :
    qlt (-9841, 5120) (-4917, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9841, 5120) (-4917, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell006 :
    qlt (-4917, 2560) (-9827, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4917, 2560) (-9827, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell007 :
    qlt (-9827, 5120) (-491, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9827, 5120) (-491, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell008 :
    qlt (-491, 256) (-9813, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-491, 256) (-9813, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell009 :
    qlt (-9813, 5120) (-4903, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9813, 5120) (-4903, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell010 :
    qlt (-4903, 2560) (-9799, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4903, 2560) (-9799, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_007_cell011 :
    qlt (-9799, 5120) (-153, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9799, 5120) (-153, 80)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_007 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_007_b = true := by
  simp only [q2F_zneg_007_b, cellsOK, root088_m3_q2F_zneg_007_cell000.1, root088_m3_q2F_zneg_007_cell000.2, root088_m3_q2F_zneg_007_cell001.1, root088_m3_q2F_zneg_007_cell001.2, root088_m3_q2F_zneg_007_cell002.1, root088_m3_q2F_zneg_007_cell002.2, root088_m3_q2F_zneg_007_cell003.1, root088_m3_q2F_zneg_007_cell003.2, root088_m3_q2F_zneg_007_cell004.1, root088_m3_q2F_zneg_007_cell004.2, root088_m3_q2F_zneg_007_cell005.1, root088_m3_q2F_zneg_007_cell005.2, root088_m3_q2F_zneg_007_cell006.1, root088_m3_q2F_zneg_007_cell006.2, root088_m3_q2F_zneg_007_cell007.1, root088_m3_q2F_zneg_007_cell007.2, root088_m3_q2F_zneg_007_cell008.1, root088_m3_q2F_zneg_007_cell008.2, root088_m3_q2F_zneg_007_cell009.1, root088_m3_q2F_zneg_007_cell009.2, root088_m3_q2F_zneg_007_cell010.1, root088_m3_q2F_zneg_007_cell010.2, root088_m3_q2F_zneg_007_cell011.1, root088_m3_q2F_zneg_007_cell011.2, Bool.true_and]

/-- Breakpoints of cells 96..107 of piece `zneg` (q = 2). -/
def q2F_zneg_008_b : List QF := [
  (-153, 80), (-1957, 1024), (-4889, 2560), (-9771, 5120),
  (-2441, 1280), (-9757, 5120), (-975, 512), (-9743, 5120),
  (-1217, 640), (-9729, 5120), (-4861, 2560), (-1943, 1024),
  (-2427, 1280)]

private theorem root088_m3_q2F_zneg_008_cell000 :
    qlt (-153, 80) (-1957, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-153, 80) (-1957, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell001 :
    qlt (-1957, 1024) (-4889, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1957, 1024) (-4889, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell002 :
    qlt (-4889, 2560) (-9771, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4889, 2560) (-9771, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell003 :
    qlt (-9771, 5120) (-2441, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9771, 5120) (-2441, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell004 :
    qlt (-2441, 1280) (-9757, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2441, 1280) (-9757, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell005 :
    qlt (-9757, 5120) (-975, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9757, 5120) (-975, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell006 :
    qlt (-975, 512) (-9743, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-975, 512) (-9743, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell007 :
    qlt (-9743, 5120) (-1217, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9743, 5120) (-1217, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell008 :
    qlt (-1217, 640) (-9729, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1217, 640) (-9729, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell009 :
    qlt (-9729, 5120) (-4861, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9729, 5120) (-4861, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell010 :
    qlt (-4861, 2560) (-1943, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4861, 2560) (-1943, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_008_cell011 :
    qlt (-1943, 1024) (-2427, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1943, 1024) (-2427, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_008 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_008_b = true := by
  simp only [q2F_zneg_008_b, cellsOK, root088_m3_q2F_zneg_008_cell000.1, root088_m3_q2F_zneg_008_cell000.2, root088_m3_q2F_zneg_008_cell001.1, root088_m3_q2F_zneg_008_cell001.2, root088_m3_q2F_zneg_008_cell002.1, root088_m3_q2F_zneg_008_cell002.2, root088_m3_q2F_zneg_008_cell003.1, root088_m3_q2F_zneg_008_cell003.2, root088_m3_q2F_zneg_008_cell004.1, root088_m3_q2F_zneg_008_cell004.2, root088_m3_q2F_zneg_008_cell005.1, root088_m3_q2F_zneg_008_cell005.2, root088_m3_q2F_zneg_008_cell006.1, root088_m3_q2F_zneg_008_cell006.2, root088_m3_q2F_zneg_008_cell007.1, root088_m3_q2F_zneg_008_cell007.2, root088_m3_q2F_zneg_008_cell008.1, root088_m3_q2F_zneg_008_cell008.2, root088_m3_q2F_zneg_008_cell009.1, root088_m3_q2F_zneg_008_cell009.2, root088_m3_q2F_zneg_008_cell010.1, root088_m3_q2F_zneg_008_cell010.2, root088_m3_q2F_zneg_008_cell011.1, root088_m3_q2F_zneg_008_cell011.2, Bool.true_and]

/-- Breakpoints of cells 108..119 of piece `zneg` (q = 2). -/
def q2F_zneg_009_b : List QF := [
  (-2427, 1280), (-9701, 5120), (-4847, 2560), (-9687, 5120),
  (-121, 64), (-9673, 5120), (-4833, 2560), (-9659, 5120),
  (-2413, 1280), (-1929, 1024), (-4819, 2560), (-9631, 5120),
  (-1203, 640)]

private theorem root088_m3_q2F_zneg_009_cell000 :
    qlt (-2427, 1280) (-9701, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2427, 1280) (-9701, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell001 :
    qlt (-9701, 5120) (-4847, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9701, 5120) (-4847, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell002 :
    qlt (-4847, 2560) (-9687, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4847, 2560) (-9687, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell003 :
    qlt (-9687, 5120) (-121, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9687, 5120) (-121, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell004 :
    qlt (-121, 64) (-9673, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-121, 64) (-9673, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell005 :
    qlt (-9673, 5120) (-4833, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9673, 5120) (-4833, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell006 :
    qlt (-4833, 2560) (-9659, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4833, 2560) (-9659, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell007 :
    qlt (-9659, 5120) (-2413, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9659, 5120) (-2413, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell008 :
    qlt (-2413, 1280) (-1929, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2413, 1280) (-1929, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell009 :
    qlt (-1929, 1024) (-4819, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1929, 1024) (-4819, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell010 :
    qlt (-4819, 2560) (-9631, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4819, 2560) (-9631, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_009_cell011 :
    qlt (-9631, 5120) (-1203, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9631, 5120) (-1203, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_009 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_009_b = true := by
  simp only [q2F_zneg_009_b, cellsOK, root088_m3_q2F_zneg_009_cell000.1, root088_m3_q2F_zneg_009_cell000.2, root088_m3_q2F_zneg_009_cell001.1, root088_m3_q2F_zneg_009_cell001.2, root088_m3_q2F_zneg_009_cell002.1, root088_m3_q2F_zneg_009_cell002.2, root088_m3_q2F_zneg_009_cell003.1, root088_m3_q2F_zneg_009_cell003.2, root088_m3_q2F_zneg_009_cell004.1, root088_m3_q2F_zneg_009_cell004.2, root088_m3_q2F_zneg_009_cell005.1, root088_m3_q2F_zneg_009_cell005.2, root088_m3_q2F_zneg_009_cell006.1, root088_m3_q2F_zneg_009_cell006.2, root088_m3_q2F_zneg_009_cell007.1, root088_m3_q2F_zneg_009_cell007.2, root088_m3_q2F_zneg_009_cell008.1, root088_m3_q2F_zneg_009_cell008.2, root088_m3_q2F_zneg_009_cell009.1, root088_m3_q2F_zneg_009_cell009.2, root088_m3_q2F_zneg_009_cell010.1, root088_m3_q2F_zneg_009_cell010.2, root088_m3_q2F_zneg_009_cell011.1, root088_m3_q2F_zneg_009_cell011.2, Bool.true_and]

/-- Breakpoints of cells 120..131 of piece `zneg` (q = 2). -/
def q2F_zneg_010_b : List QF := [
  (-1203, 640), (-9617, 5120), (-961, 512), (-9603, 5120),
  (-2399, 1280), (-9589, 5120), (-4791, 2560), (-1915, 1024),
  (-299, 160), (-9561, 5120), (-4777, 2560), (-9547, 5120),
  (-477, 256)]

private theorem root088_m3_q2F_zneg_010_cell000 :
    qlt (-1203, 640) (-9617, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1203, 640) (-9617, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell001 :
    qlt (-9617, 5120) (-961, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9617, 5120) (-961, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell002 :
    qlt (-961, 512) (-9603, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-961, 512) (-9603, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell003 :
    qlt (-9603, 5120) (-2399, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9603, 5120) (-2399, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell004 :
    qlt (-2399, 1280) (-9589, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2399, 1280) (-9589, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell005 :
    qlt (-9589, 5120) (-4791, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9589, 5120) (-4791, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell006 :
    qlt (-4791, 2560) (-1915, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4791, 2560) (-1915, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell007 :
    qlt (-1915, 1024) (-299, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1915, 1024) (-299, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell008 :
    qlt (-299, 160) (-9561, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-299, 160) (-9561, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell009 :
    qlt (-9561, 5120) (-4777, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9561, 5120) (-4777, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell010 :
    qlt (-4777, 2560) (-9547, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4777, 2560) (-9547, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_010_cell011 :
    qlt (-9547, 5120) (-477, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9547, 5120) (-477, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_010 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_010_b = true := by
  simp only [q2F_zneg_010_b, cellsOK, root088_m3_q2F_zneg_010_cell000.1, root088_m3_q2F_zneg_010_cell000.2, root088_m3_q2F_zneg_010_cell001.1, root088_m3_q2F_zneg_010_cell001.2, root088_m3_q2F_zneg_010_cell002.1, root088_m3_q2F_zneg_010_cell002.2, root088_m3_q2F_zneg_010_cell003.1, root088_m3_q2F_zneg_010_cell003.2, root088_m3_q2F_zneg_010_cell004.1, root088_m3_q2F_zneg_010_cell004.2, root088_m3_q2F_zneg_010_cell005.1, root088_m3_q2F_zneg_010_cell005.2, root088_m3_q2F_zneg_010_cell006.1, root088_m3_q2F_zneg_010_cell006.2, root088_m3_q2F_zneg_010_cell007.1, root088_m3_q2F_zneg_010_cell007.2, root088_m3_q2F_zneg_010_cell008.1, root088_m3_q2F_zneg_010_cell008.2, root088_m3_q2F_zneg_010_cell009.1, root088_m3_q2F_zneg_010_cell009.2, root088_m3_q2F_zneg_010_cell010.1, root088_m3_q2F_zneg_010_cell010.2, root088_m3_q2F_zneg_010_cell011.1, root088_m3_q2F_zneg_010_cell011.2, Bool.true_and]

/-- Breakpoints of cells 132..143 of piece `zneg` (q = 2). -/
def q2F_zneg_011_b : List QF := [
  (-477, 256), (-9533, 5120), (-4763, 2560), (-9519, 5120),
  (-1189, 640), (-1901, 1024), (-4749, 2560), (-9491, 5120),
  (-2371, 1280), (-9477, 5120), (-947, 512), (-9463, 5120),
  (-591, 320)]

private theorem root088_m3_q2F_zneg_011_cell000 :
    qlt (-477, 256) (-9533, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-477, 256) (-9533, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell001 :
    qlt (-9533, 5120) (-4763, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9533, 5120) (-4763, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell002 :
    qlt (-4763, 2560) (-9519, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4763, 2560) (-9519, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell003 :
    qlt (-9519, 5120) (-1189, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9519, 5120) (-1189, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell004 :
    qlt (-1189, 640) (-1901, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1189, 640) (-1901, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell005 :
    qlt (-1901, 1024) (-4749, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1901, 1024) (-4749, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell006 :
    qlt (-4749, 2560) (-9491, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4749, 2560) (-9491, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell007 :
    qlt (-9491, 5120) (-2371, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9491, 5120) (-2371, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell008 :
    qlt (-2371, 1280) (-9477, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2371, 1280) (-9477, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell009 :
    qlt (-9477, 5120) (-947, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9477, 5120) (-947, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell010 :
    qlt (-947, 512) (-9463, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-947, 512) (-9463, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_011_cell011 :
    qlt (-9463, 5120) (-591, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9463, 5120) (-591, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_011 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_011_b = true := by
  simp only [q2F_zneg_011_b, cellsOK, root088_m3_q2F_zneg_011_cell000.1, root088_m3_q2F_zneg_011_cell000.2, root088_m3_q2F_zneg_011_cell001.1, root088_m3_q2F_zneg_011_cell001.2, root088_m3_q2F_zneg_011_cell002.1, root088_m3_q2F_zneg_011_cell002.2, root088_m3_q2F_zneg_011_cell003.1, root088_m3_q2F_zneg_011_cell003.2, root088_m3_q2F_zneg_011_cell004.1, root088_m3_q2F_zneg_011_cell004.2, root088_m3_q2F_zneg_011_cell005.1, root088_m3_q2F_zneg_011_cell005.2, root088_m3_q2F_zneg_011_cell006.1, root088_m3_q2F_zneg_011_cell006.2, root088_m3_q2F_zneg_011_cell007.1, root088_m3_q2F_zneg_011_cell007.2, root088_m3_q2F_zneg_011_cell008.1, root088_m3_q2F_zneg_011_cell008.2, root088_m3_q2F_zneg_011_cell009.1, root088_m3_q2F_zneg_011_cell009.2, root088_m3_q2F_zneg_011_cell010.1, root088_m3_q2F_zneg_011_cell010.2, root088_m3_q2F_zneg_011_cell011.1, root088_m3_q2F_zneg_011_cell011.2, Bool.true_and]

/-- Breakpoints of cells 144..155 of piece `zneg` (q = 2). -/
def q2F_zneg_012_b : List QF := [
  (-591, 320), (-9449, 5120), (-4721, 2560), (-1887, 1024),
  (-2357, 1280), (-9421, 5120), (-4707, 2560), (-9407, 5120),
  (-235, 128), (-9393, 5120), (-4693, 2560), (-9379, 5120),
  (-2343, 1280)]

private theorem root088_m3_q2F_zneg_012_cell000 :
    qlt (-591, 320) (-9449, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-591, 320) (-9449, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell001 :
    qlt (-9449, 5120) (-4721, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9449, 5120) (-4721, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell002 :
    qlt (-4721, 2560) (-1887, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4721, 2560) (-1887, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell003 :
    qlt (-1887, 1024) (-2357, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1887, 1024) (-2357, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell004 :
    qlt (-2357, 1280) (-9421, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2357, 1280) (-9421, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell005 :
    qlt (-9421, 5120) (-4707, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9421, 5120) (-4707, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell006 :
    qlt (-4707, 2560) (-9407, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4707, 2560) (-9407, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell007 :
    qlt (-9407, 5120) (-235, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9407, 5120) (-235, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell008 :
    qlt (-235, 128) (-9393, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-235, 128) (-9393, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell009 :
    qlt (-9393, 5120) (-4693, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9393, 5120) (-4693, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell010 :
    qlt (-4693, 2560) (-9379, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4693, 2560) (-9379, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_012_cell011 :
    qlt (-9379, 5120) (-2343, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9379, 5120) (-2343, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_012 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_012_b = true := by
  simp only [q2F_zneg_012_b, cellsOK, root088_m3_q2F_zneg_012_cell000.1, root088_m3_q2F_zneg_012_cell000.2, root088_m3_q2F_zneg_012_cell001.1, root088_m3_q2F_zneg_012_cell001.2, root088_m3_q2F_zneg_012_cell002.1, root088_m3_q2F_zneg_012_cell002.2, root088_m3_q2F_zneg_012_cell003.1, root088_m3_q2F_zneg_012_cell003.2, root088_m3_q2F_zneg_012_cell004.1, root088_m3_q2F_zneg_012_cell004.2, root088_m3_q2F_zneg_012_cell005.1, root088_m3_q2F_zneg_012_cell005.2, root088_m3_q2F_zneg_012_cell006.1, root088_m3_q2F_zneg_012_cell006.2, root088_m3_q2F_zneg_012_cell007.1, root088_m3_q2F_zneg_012_cell007.2, root088_m3_q2F_zneg_012_cell008.1, root088_m3_q2F_zneg_012_cell008.2, root088_m3_q2F_zneg_012_cell009.1, root088_m3_q2F_zneg_012_cell009.2, root088_m3_q2F_zneg_012_cell010.1, root088_m3_q2F_zneg_012_cell010.2, root088_m3_q2F_zneg_012_cell011.1, root088_m3_q2F_zneg_012_cell011.2, Bool.true_and]

/-- Breakpoints of cells 156..167 of piece `zneg` (q = 2). -/
def q2F_zneg_013_b : List QF := [
  (-2343, 1280), (-1873, 1024), (-4679, 2560), (-9351, 5120),
  (-73, 40), (-9337, 5120), (-933, 512), (-9323, 5120),
  (-2329, 1280), (-9309, 5120), (-4651, 2560), (-1859, 1024),
  (-1161, 640)]

private theorem root088_m3_q2F_zneg_013_cell000 :
    qlt (-2343, 1280) (-1873, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2343, 1280) (-1873, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell001 :
    qlt (-1873, 1024) (-4679, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1873, 1024) (-4679, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell002 :
    qlt (-4679, 2560) (-9351, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4679, 2560) (-9351, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell003 :
    qlt (-9351, 5120) (-73, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9351, 5120) (-73, 40)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell004 :
    qlt (-73, 40) (-9337, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-73, 40) (-9337, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell005 :
    qlt (-9337, 5120) (-933, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9337, 5120) (-933, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell006 :
    qlt (-933, 512) (-9323, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-933, 512) (-9323, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell007 :
    qlt (-9323, 5120) (-2329, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9323, 5120) (-2329, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell008 :
    qlt (-2329, 1280) (-9309, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2329, 1280) (-9309, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell009 :
    qlt (-9309, 5120) (-4651, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9309, 5120) (-4651, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell010 :
    qlt (-4651, 2560) (-1859, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4651, 2560) (-1859, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_013_cell011 :
    qlt (-1859, 1024) (-1161, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1859, 1024) (-1161, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_013 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_013_b = true := by
  simp only [q2F_zneg_013_b, cellsOK, root088_m3_q2F_zneg_013_cell000.1, root088_m3_q2F_zneg_013_cell000.2, root088_m3_q2F_zneg_013_cell001.1, root088_m3_q2F_zneg_013_cell001.2, root088_m3_q2F_zneg_013_cell002.1, root088_m3_q2F_zneg_013_cell002.2, root088_m3_q2F_zneg_013_cell003.1, root088_m3_q2F_zneg_013_cell003.2, root088_m3_q2F_zneg_013_cell004.1, root088_m3_q2F_zneg_013_cell004.2, root088_m3_q2F_zneg_013_cell005.1, root088_m3_q2F_zneg_013_cell005.2, root088_m3_q2F_zneg_013_cell006.1, root088_m3_q2F_zneg_013_cell006.2, root088_m3_q2F_zneg_013_cell007.1, root088_m3_q2F_zneg_013_cell007.2, root088_m3_q2F_zneg_013_cell008.1, root088_m3_q2F_zneg_013_cell008.2, root088_m3_q2F_zneg_013_cell009.1, root088_m3_q2F_zneg_013_cell009.2, root088_m3_q2F_zneg_013_cell010.1, root088_m3_q2F_zneg_013_cell010.2, root088_m3_q2F_zneg_013_cell011.1, root088_m3_q2F_zneg_013_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
