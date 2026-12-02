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

/-- Breakpoints of cells 840..851 of piece `zneg` (q = 4). -/
def q4F_zneg_070_b : List QF := [
  (-7509, 5120), (-1873, 1280), (-1495, 1024), (-3729, 2560),
  (-7441, 5120), (-29, 20), (-7407, 5120), (-739, 512),
  (-7373, 5120), (-1839, 1280), (-7339, 5120), (-3661, 2560),
  (-1461, 1024)]

private theorem root088_m3_q4F_zneg_070_cell000 :
    qlt (-7509, 5120) (-1873, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7509, 5120) (-1873, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell001 :
    qlt (-1873, 1280) (-1495, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1873, 1280) (-1495, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell002 :
    qlt (-1495, 1024) (-3729, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1495, 1024) (-3729, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell003 :
    qlt (-3729, 2560) (-7441, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3729, 2560) (-7441, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell004 :
    qlt (-7441, 5120) (-29, 20) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7441, 5120) (-29, 20)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell005 :
    qlt (-29, 20) (-7407, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-29, 20) (-7407, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell006 :
    qlt (-7407, 5120) (-739, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7407, 5120) (-739, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell007 :
    qlt (-739, 512) (-7373, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-739, 512) (-7373, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell008 :
    qlt (-7373, 5120) (-1839, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7373, 5120) (-1839, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell009 :
    qlt (-1839, 1280) (-7339, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1839, 1280) (-7339, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell010 :
    qlt (-7339, 5120) (-3661, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7339, 5120) (-3661, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_070_cell011 :
    qlt (-3661, 2560) (-1461, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3661, 2560) (-1461, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_070 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_070_b = true := by
  simp only [q4F_zneg_070_b, cellsOK, root088_m3_q4F_zneg_070_cell000.1, root088_m3_q4F_zneg_070_cell000.2, root088_m3_q4F_zneg_070_cell001.1, root088_m3_q4F_zneg_070_cell001.2, root088_m3_q4F_zneg_070_cell002.1, root088_m3_q4F_zneg_070_cell002.2, root088_m3_q4F_zneg_070_cell003.1, root088_m3_q4F_zneg_070_cell003.2, root088_m3_q4F_zneg_070_cell004.1, root088_m3_q4F_zneg_070_cell004.2, root088_m3_q4F_zneg_070_cell005.1, root088_m3_q4F_zneg_070_cell005.2, root088_m3_q4F_zneg_070_cell006.1, root088_m3_q4F_zneg_070_cell006.2, root088_m3_q4F_zneg_070_cell007.1, root088_m3_q4F_zneg_070_cell007.2, root088_m3_q4F_zneg_070_cell008.1, root088_m3_q4F_zneg_070_cell008.2, root088_m3_q4F_zneg_070_cell009.1, root088_m3_q4F_zneg_070_cell009.2, root088_m3_q4F_zneg_070_cell010.1, root088_m3_q4F_zneg_070_cell010.2, root088_m3_q4F_zneg_070_cell011.1, root088_m3_q4F_zneg_070_cell011.2, Bool.true_and]

/-- Breakpoints of cells 852..863 of piece `zneg` (q = 4). -/
def q4F_zneg_071_b : List QF := [
  (-1461, 1024), (-911, 640), (-7271, 5120), (-3627, 2560),
  (-7237, 5120), (-361, 256), (-7203, 5120), (-3593, 2560),
  (-7169, 5120), (-447, 320), (-1427, 1024), (-3559, 2560),
  (-7101, 5120)]

private theorem root088_m3_q4F_zneg_071_cell000 :
    qlt (-1461, 1024) (-911, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1461, 1024) (-911, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell001 :
    qlt (-911, 640) (-7271, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-911, 640) (-7271, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell002 :
    qlt (-7271, 5120) (-3627, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7271, 5120) (-3627, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell003 :
    qlt (-3627, 2560) (-7237, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3627, 2560) (-7237, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell004 :
    qlt (-7237, 5120) (-361, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7237, 5120) (-361, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell005 :
    qlt (-361, 256) (-7203, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-361, 256) (-7203, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell006 :
    qlt (-7203, 5120) (-3593, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7203, 5120) (-3593, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell007 :
    qlt (-3593, 2560) (-7169, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3593, 2560) (-7169, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell008 :
    qlt (-7169, 5120) (-447, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7169, 5120) (-447, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell009 :
    qlt (-447, 320) (-1427, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-447, 320) (-1427, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell010 :
    qlt (-1427, 1024) (-3559, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1427, 1024) (-3559, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_071_cell011 :
    qlt (-3559, 2560) (-7101, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3559, 2560) (-7101, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_071 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_071_b = true := by
  simp only [q4F_zneg_071_b, cellsOK, root088_m3_q4F_zneg_071_cell000.1, root088_m3_q4F_zneg_071_cell000.2, root088_m3_q4F_zneg_071_cell001.1, root088_m3_q4F_zneg_071_cell001.2, root088_m3_q4F_zneg_071_cell002.1, root088_m3_q4F_zneg_071_cell002.2, root088_m3_q4F_zneg_071_cell003.1, root088_m3_q4F_zneg_071_cell003.2, root088_m3_q4F_zneg_071_cell004.1, root088_m3_q4F_zneg_071_cell004.2, root088_m3_q4F_zneg_071_cell005.1, root088_m3_q4F_zneg_071_cell005.2, root088_m3_q4F_zneg_071_cell006.1, root088_m3_q4F_zneg_071_cell006.2, root088_m3_q4F_zneg_071_cell007.1, root088_m3_q4F_zneg_071_cell007.2, root088_m3_q4F_zneg_071_cell008.1, root088_m3_q4F_zneg_071_cell008.2, root088_m3_q4F_zneg_071_cell009.1, root088_m3_q4F_zneg_071_cell009.2, root088_m3_q4F_zneg_071_cell010.1, root088_m3_q4F_zneg_071_cell010.2, root088_m3_q4F_zneg_071_cell011.1, root088_m3_q4F_zneg_071_cell011.2, Bool.true_and]

/-- Breakpoints of cells 864..875 of piece `zneg` (q = 4). -/
def q4F_zneg_072_b : List QF := [
  (-7101, 5120), (-1771, 1280), (-7067, 5120), (-705, 512),
  (-7033, 5120), (-877, 640), (-6999, 5120), (-3491, 2560),
  (-1393, 1024), (-1737, 1280), (-6931, 5120), (-3457, 2560),
  (-6897, 5120)]

private theorem root088_m3_q4F_zneg_072_cell000 :
    qlt (-7101, 5120) (-1771, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7101, 5120) (-1771, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell001 :
    qlt (-1771, 1280) (-7067, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1771, 1280) (-7067, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell002 :
    qlt (-7067, 5120) (-705, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7067, 5120) (-705, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell003 :
    qlt (-705, 512) (-7033, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-705, 512) (-7033, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell004 :
    qlt (-7033, 5120) (-877, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7033, 5120) (-877, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell005 :
    qlt (-877, 640) (-6999, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-877, 640) (-6999, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell006 :
    qlt (-6999, 5120) (-3491, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6999, 5120) (-3491, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell007 :
    qlt (-3491, 2560) (-1393, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3491, 2560) (-1393, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell008 :
    qlt (-1393, 1024) (-1737, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1393, 1024) (-1737, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell009 :
    qlt (-1737, 1280) (-6931, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1737, 1280) (-6931, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell010 :
    qlt (-6931, 5120) (-3457, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6931, 5120) (-3457, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_072_cell011 :
    qlt (-3457, 2560) (-6897, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3457, 2560) (-6897, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_072 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_072_b = true := by
  simp only [q4F_zneg_072_b, cellsOK, root088_m3_q4F_zneg_072_cell000.1, root088_m3_q4F_zneg_072_cell000.2, root088_m3_q4F_zneg_072_cell001.1, root088_m3_q4F_zneg_072_cell001.2, root088_m3_q4F_zneg_072_cell002.1, root088_m3_q4F_zneg_072_cell002.2, root088_m3_q4F_zneg_072_cell003.1, root088_m3_q4F_zneg_072_cell003.2, root088_m3_q4F_zneg_072_cell004.1, root088_m3_q4F_zneg_072_cell004.2, root088_m3_q4F_zneg_072_cell005.1, root088_m3_q4F_zneg_072_cell005.2, root088_m3_q4F_zneg_072_cell006.1, root088_m3_q4F_zneg_072_cell006.2, root088_m3_q4F_zneg_072_cell007.1, root088_m3_q4F_zneg_072_cell007.2, root088_m3_q4F_zneg_072_cell008.1, root088_m3_q4F_zneg_072_cell008.2, root088_m3_q4F_zneg_072_cell009.1, root088_m3_q4F_zneg_072_cell009.2, root088_m3_q4F_zneg_072_cell010.1, root088_m3_q4F_zneg_072_cell010.2, root088_m3_q4F_zneg_072_cell011.1, root088_m3_q4F_zneg_072_cell011.2, Bool.true_and]

/-- Breakpoints of cells 876..887 of piece `zneg` (q = 4). -/
def q4F_zneg_073_b : List QF := [
  (-6897, 5120), (-43, 32), (-6863, 5120), (-3423, 2560),
  (-6829, 5120), (-1703, 1280), (-1359, 1024), (-3389, 2560),
  (-6761, 5120), (-843, 640), (-6727, 5120), (-671, 512),
  (-6693, 5120)]

private theorem root088_m3_q4F_zneg_073_cell000 :
    qlt (-6897, 5120) (-43, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6897, 5120) (-43, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell001 :
    qlt (-43, 32) (-6863, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-43, 32) (-6863, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell002 :
    qlt (-6863, 5120) (-3423, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6863, 5120) (-3423, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell003 :
    qlt (-3423, 2560) (-6829, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3423, 2560) (-6829, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell004 :
    qlt (-6829, 5120) (-1703, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6829, 5120) (-1703, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell005 :
    qlt (-1703, 1280) (-1359, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1703, 1280) (-1359, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell006 :
    qlt (-1359, 1024) (-3389, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1359, 1024) (-3389, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell007 :
    qlt (-3389, 2560) (-6761, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3389, 2560) (-6761, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell008 :
    qlt (-6761, 5120) (-843, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6761, 5120) (-843, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell009 :
    qlt (-843, 640) (-6727, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-843, 640) (-6727, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell010 :
    qlt (-6727, 5120) (-671, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6727, 5120) (-671, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_073_cell011 :
    qlt (-671, 512) (-6693, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-671, 512) (-6693, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_073 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_073_b = true := by
  simp only [q4F_zneg_073_b, cellsOK, root088_m3_q4F_zneg_073_cell000.1, root088_m3_q4F_zneg_073_cell000.2, root088_m3_q4F_zneg_073_cell001.1, root088_m3_q4F_zneg_073_cell001.2, root088_m3_q4F_zneg_073_cell002.1, root088_m3_q4F_zneg_073_cell002.2, root088_m3_q4F_zneg_073_cell003.1, root088_m3_q4F_zneg_073_cell003.2, root088_m3_q4F_zneg_073_cell004.1, root088_m3_q4F_zneg_073_cell004.2, root088_m3_q4F_zneg_073_cell005.1, root088_m3_q4F_zneg_073_cell005.2, root088_m3_q4F_zneg_073_cell006.1, root088_m3_q4F_zneg_073_cell006.2, root088_m3_q4F_zneg_073_cell007.1, root088_m3_q4F_zneg_073_cell007.2, root088_m3_q4F_zneg_073_cell008.1, root088_m3_q4F_zneg_073_cell008.2, root088_m3_q4F_zneg_073_cell009.1, root088_m3_q4F_zneg_073_cell009.2, root088_m3_q4F_zneg_073_cell010.1, root088_m3_q4F_zneg_073_cell010.2, root088_m3_q4F_zneg_073_cell011.1, root088_m3_q4F_zneg_073_cell011.2, Bool.true_and]

/-- Breakpoints of cells 888..899 of piece `zneg` (q = 4). -/
def q4F_zneg_074_b : List QF := [
  (-6693, 5120), (-1669, 1280), (-6659, 5120), (-3321, 2560),
  (-1325, 1024), (-413, 320), (-6591, 5120), (-3287, 2560),
  (-6557, 5120), (-327, 256), (-6523, 5120), (-3253, 2560),
  (-6489, 5120)]

private theorem root088_m3_q4F_zneg_074_cell000 :
    qlt (-6693, 5120) (-1669, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6693, 5120) (-1669, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell001 :
    qlt (-1669, 1280) (-6659, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1669, 1280) (-6659, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell002 :
    qlt (-6659, 5120) (-3321, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6659, 5120) (-3321, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell003 :
    qlt (-3321, 2560) (-1325, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3321, 2560) (-1325, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell004 :
    qlt (-1325, 1024) (-413, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1325, 1024) (-413, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell005 :
    qlt (-413, 320) (-6591, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-413, 320) (-6591, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell006 :
    qlt (-6591, 5120) (-3287, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6591, 5120) (-3287, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell007 :
    qlt (-3287, 2560) (-6557, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3287, 2560) (-6557, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell008 :
    qlt (-6557, 5120) (-327, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6557, 5120) (-327, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell009 :
    qlt (-327, 256) (-6523, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-327, 256) (-6523, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell010 :
    qlt (-6523, 5120) (-3253, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6523, 5120) (-3253, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_074_cell011 :
    qlt (-3253, 2560) (-6489, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3253, 2560) (-6489, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_074 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_074_b = true := by
  simp only [q4F_zneg_074_b, cellsOK, root088_m3_q4F_zneg_074_cell000.1, root088_m3_q4F_zneg_074_cell000.2, root088_m3_q4F_zneg_074_cell001.1, root088_m3_q4F_zneg_074_cell001.2, root088_m3_q4F_zneg_074_cell002.1, root088_m3_q4F_zneg_074_cell002.2, root088_m3_q4F_zneg_074_cell003.1, root088_m3_q4F_zneg_074_cell003.2, root088_m3_q4F_zneg_074_cell004.1, root088_m3_q4F_zneg_074_cell004.2, root088_m3_q4F_zneg_074_cell005.1, root088_m3_q4F_zneg_074_cell005.2, root088_m3_q4F_zneg_074_cell006.1, root088_m3_q4F_zneg_074_cell006.2, root088_m3_q4F_zneg_074_cell007.1, root088_m3_q4F_zneg_074_cell007.2, root088_m3_q4F_zneg_074_cell008.1, root088_m3_q4F_zneg_074_cell008.2, root088_m3_q4F_zneg_074_cell009.1, root088_m3_q4F_zneg_074_cell009.2, root088_m3_q4F_zneg_074_cell010.1, root088_m3_q4F_zneg_074_cell010.2, root088_m3_q4F_zneg_074_cell011.1, root088_m3_q4F_zneg_074_cell011.2, Bool.true_and]

/-- Breakpoints of cells 900..911 of piece `zneg` (q = 4). -/
def q4F_zneg_075_b : List QF := [
  (-6489, 5120), (-809, 640), (-1291, 1024), (-3219, 2560),
  (-6421, 5120), (-1601, 1280), (-6387, 5120), (-637, 512),
  (-6353, 5120), (-99, 80), (-6319, 5120), (-3151, 2560),
  (-1257, 1024)]

private theorem root088_m3_q4F_zneg_075_cell000 :
    qlt (-6489, 5120) (-809, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6489, 5120) (-809, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell001 :
    qlt (-809, 640) (-1291, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-809, 640) (-1291, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell002 :
    qlt (-1291, 1024) (-3219, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1291, 1024) (-3219, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell003 :
    qlt (-3219, 2560) (-6421, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3219, 2560) (-6421, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell004 :
    qlt (-6421, 5120) (-1601, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6421, 5120) (-1601, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell005 :
    qlt (-1601, 1280) (-6387, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1601, 1280) (-6387, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell006 :
    qlt (-6387, 5120) (-637, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6387, 5120) (-637, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell007 :
    qlt (-637, 512) (-6353, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-637, 512) (-6353, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell008 :
    qlt (-6353, 5120) (-99, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6353, 5120) (-99, 80)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell009 :
    qlt (-99, 80) (-6319, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-99, 80) (-6319, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell010 :
    qlt (-6319, 5120) (-3151, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6319, 5120) (-3151, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_075_cell011 :
    qlt (-3151, 2560) (-1257, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3151, 2560) (-1257, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_075 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_075_b = true := by
  simp only [q4F_zneg_075_b, cellsOK, root088_m3_q4F_zneg_075_cell000.1, root088_m3_q4F_zneg_075_cell000.2, root088_m3_q4F_zneg_075_cell001.1, root088_m3_q4F_zneg_075_cell001.2, root088_m3_q4F_zneg_075_cell002.1, root088_m3_q4F_zneg_075_cell002.2, root088_m3_q4F_zneg_075_cell003.1, root088_m3_q4F_zneg_075_cell003.2, root088_m3_q4F_zneg_075_cell004.1, root088_m3_q4F_zneg_075_cell004.2, root088_m3_q4F_zneg_075_cell005.1, root088_m3_q4F_zneg_075_cell005.2, root088_m3_q4F_zneg_075_cell006.1, root088_m3_q4F_zneg_075_cell006.2, root088_m3_q4F_zneg_075_cell007.1, root088_m3_q4F_zneg_075_cell007.2, root088_m3_q4F_zneg_075_cell008.1, root088_m3_q4F_zneg_075_cell008.2, root088_m3_q4F_zneg_075_cell009.1, root088_m3_q4F_zneg_075_cell009.2, root088_m3_q4F_zneg_075_cell010.1, root088_m3_q4F_zneg_075_cell010.2, root088_m3_q4F_zneg_075_cell011.1, root088_m3_q4F_zneg_075_cell011.2, Bool.true_and]

/-- Breakpoints of cells 912..923 of piece `zneg` (q = 4). -/
def q4F_zneg_076_b : List QF := [
  (-1257, 1024), (-1567, 1280), (-6251, 5120), (-3117, 2560),
  (-6217, 5120), (-155, 128), (-6183, 5120), (-3083, 2560),
  (-6149, 5120), (-1533, 1280), (-1223, 1024), (-3049, 2560),
  (-6081, 5120)]

private theorem root088_m3_q4F_zneg_076_cell000 :
    qlt (-1257, 1024) (-1567, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1257, 1024) (-1567, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell001 :
    qlt (-1567, 1280) (-6251, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1567, 1280) (-6251, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell002 :
    qlt (-6251, 5120) (-3117, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6251, 5120) (-3117, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell003 :
    qlt (-3117, 2560) (-6217, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3117, 2560) (-6217, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell004 :
    qlt (-6217, 5120) (-155, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6217, 5120) (-155, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell005 :
    qlt (-155, 128) (-6183, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-155, 128) (-6183, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell006 :
    qlt (-6183, 5120) (-3083, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6183, 5120) (-3083, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell007 :
    qlt (-3083, 2560) (-6149, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3083, 2560) (-6149, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell008 :
    qlt (-6149, 5120) (-1533, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6149, 5120) (-1533, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell009 :
    qlt (-1533, 1280) (-1223, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1533, 1280) (-1223, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell010 :
    qlt (-1223, 1024) (-3049, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1223, 1024) (-3049, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_076_cell011 :
    qlt (-3049, 2560) (-6081, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3049, 2560) (-6081, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_076 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_076_b = true := by
  simp only [q4F_zneg_076_b, cellsOK, root088_m3_q4F_zneg_076_cell000.1, root088_m3_q4F_zneg_076_cell000.2, root088_m3_q4F_zneg_076_cell001.1, root088_m3_q4F_zneg_076_cell001.2, root088_m3_q4F_zneg_076_cell002.1, root088_m3_q4F_zneg_076_cell002.2, root088_m3_q4F_zneg_076_cell003.1, root088_m3_q4F_zneg_076_cell003.2, root088_m3_q4F_zneg_076_cell004.1, root088_m3_q4F_zneg_076_cell004.2, root088_m3_q4F_zneg_076_cell005.1, root088_m3_q4F_zneg_076_cell005.2, root088_m3_q4F_zneg_076_cell006.1, root088_m3_q4F_zneg_076_cell006.2, root088_m3_q4F_zneg_076_cell007.1, root088_m3_q4F_zneg_076_cell007.2, root088_m3_q4F_zneg_076_cell008.1, root088_m3_q4F_zneg_076_cell008.2, root088_m3_q4F_zneg_076_cell009.1, root088_m3_q4F_zneg_076_cell009.2, root088_m3_q4F_zneg_076_cell010.1, root088_m3_q4F_zneg_076_cell010.2, root088_m3_q4F_zneg_076_cell011.1, root088_m3_q4F_zneg_076_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
