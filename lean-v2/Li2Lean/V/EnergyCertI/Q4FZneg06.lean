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

/-- Breakpoints of cells 504..515 of piece `zneg` (q = 4). -/
def q4F_zneg_042_b : List QF := [
  (-13221, 5120), (-3301, 1280), (-13187, 5120), (-1317, 512),
  (-13153, 5120), (-821, 320), (-13119, 5120), (-6551, 2560),
  (-2617, 1024), (-3267, 1280), (-13051, 5120), (-6517, 2560),
  (-13017, 5120)]

private theorem root088_m3_q4F_zneg_042_cell000 :
    qlt (-13221, 5120) (-3301, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13221, 5120) (-3301, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell001 :
    qlt (-3301, 1280) (-13187, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3301, 1280) (-13187, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell002 :
    qlt (-13187, 5120) (-1317, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13187, 5120) (-1317, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell003 :
    qlt (-1317, 512) (-13153, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1317, 512) (-13153, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell004 :
    qlt (-13153, 5120) (-821, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13153, 5120) (-821, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell005 :
    qlt (-821, 320) (-13119, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-821, 320) (-13119, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell006 :
    qlt (-13119, 5120) (-6551, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13119, 5120) (-6551, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell007 :
    qlt (-6551, 2560) (-2617, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6551, 2560) (-2617, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell008 :
    qlt (-2617, 1024) (-3267, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2617, 1024) (-3267, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell009 :
    qlt (-3267, 1280) (-13051, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3267, 1280) (-13051, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell010 :
    qlt (-13051, 5120) (-6517, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13051, 5120) (-6517, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_042_cell011 :
    qlt (-6517, 2560) (-13017, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6517, 2560) (-13017, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_042 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_042_b = true := by
  simp only [q4F_zneg_042_b, cellsOK, root088_m3_q4F_zneg_042_cell000.1, root088_m3_q4F_zneg_042_cell000.2, root088_m3_q4F_zneg_042_cell001.1, root088_m3_q4F_zneg_042_cell001.2, root088_m3_q4F_zneg_042_cell002.1, root088_m3_q4F_zneg_042_cell002.2, root088_m3_q4F_zneg_042_cell003.1, root088_m3_q4F_zneg_042_cell003.2, root088_m3_q4F_zneg_042_cell004.1, root088_m3_q4F_zneg_042_cell004.2, root088_m3_q4F_zneg_042_cell005.1, root088_m3_q4F_zneg_042_cell005.2, root088_m3_q4F_zneg_042_cell006.1, root088_m3_q4F_zneg_042_cell006.2, root088_m3_q4F_zneg_042_cell007.1, root088_m3_q4F_zneg_042_cell007.2, root088_m3_q4F_zneg_042_cell008.1, root088_m3_q4F_zneg_042_cell008.2, root088_m3_q4F_zneg_042_cell009.1, root088_m3_q4F_zneg_042_cell009.2, root088_m3_q4F_zneg_042_cell010.1, root088_m3_q4F_zneg_042_cell010.2, root088_m3_q4F_zneg_042_cell011.1, root088_m3_q4F_zneg_042_cell011.2, Bool.true_and]

/-- Breakpoints of cells 516..527 of piece `zneg` (q = 4). -/
def q4F_zneg_043_b : List QF := [
  (-13017, 5120), (-325, 128), (-12983, 5120), (-6483, 2560),
  (-12949, 5120), (-3233, 1280), (-2583, 1024), (-6449, 2560),
  (-12881, 5120), (-201, 80), (-12847, 5120), (-1283, 512),
  (-12813, 5120)]

private theorem root088_m3_q4F_zneg_043_cell000 :
    qlt (-13017, 5120) (-325, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13017, 5120) (-325, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell001 :
    qlt (-325, 128) (-12983, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-325, 128) (-12983, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell002 :
    qlt (-12983, 5120) (-6483, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12983, 5120) (-6483, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell003 :
    qlt (-6483, 2560) (-12949, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6483, 2560) (-12949, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell004 :
    qlt (-12949, 5120) (-3233, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12949, 5120) (-3233, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell005 :
    qlt (-3233, 1280) (-2583, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3233, 1280) (-2583, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell006 :
    qlt (-2583, 1024) (-6449, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2583, 1024) (-6449, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell007 :
    qlt (-6449, 2560) (-12881, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6449, 2560) (-12881, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell008 :
    qlt (-12881, 5120) (-201, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12881, 5120) (-201, 80)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell009 :
    qlt (-201, 80) (-12847, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-201, 80) (-12847, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell010 :
    qlt (-12847, 5120) (-1283, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12847, 5120) (-1283, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_043_cell011 :
    qlt (-1283, 512) (-12813, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1283, 512) (-12813, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_043 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_043_b = true := by
  simp only [q4F_zneg_043_b, cellsOK, root088_m3_q4F_zneg_043_cell000.1, root088_m3_q4F_zneg_043_cell000.2, root088_m3_q4F_zneg_043_cell001.1, root088_m3_q4F_zneg_043_cell001.2, root088_m3_q4F_zneg_043_cell002.1, root088_m3_q4F_zneg_043_cell002.2, root088_m3_q4F_zneg_043_cell003.1, root088_m3_q4F_zneg_043_cell003.2, root088_m3_q4F_zneg_043_cell004.1, root088_m3_q4F_zneg_043_cell004.2, root088_m3_q4F_zneg_043_cell005.1, root088_m3_q4F_zneg_043_cell005.2, root088_m3_q4F_zneg_043_cell006.1, root088_m3_q4F_zneg_043_cell006.2, root088_m3_q4F_zneg_043_cell007.1, root088_m3_q4F_zneg_043_cell007.2, root088_m3_q4F_zneg_043_cell008.1, root088_m3_q4F_zneg_043_cell008.2, root088_m3_q4F_zneg_043_cell009.1, root088_m3_q4F_zneg_043_cell009.2, root088_m3_q4F_zneg_043_cell010.1, root088_m3_q4F_zneg_043_cell010.2, root088_m3_q4F_zneg_043_cell011.1, root088_m3_q4F_zneg_043_cell011.2, Bool.true_and]

/-- Breakpoints of cells 528..539 of piece `zneg` (q = 4). -/
def q4F_zneg_044_b : List QF := [
  (-12813, 5120), (-3199, 1280), (-12779, 5120), (-6381, 2560),
  (-2549, 1024), (-1591, 640), (-12711, 5120), (-6347, 2560),
  (-12677, 5120), (-633, 256), (-12643, 5120), (-6313, 2560),
  (-12609, 5120)]

private theorem root088_m3_q4F_zneg_044_cell000 :
    qlt (-12813, 5120) (-3199, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12813, 5120) (-3199, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell001 :
    qlt (-3199, 1280) (-12779, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3199, 1280) (-12779, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell002 :
    qlt (-12779, 5120) (-6381, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12779, 5120) (-6381, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell003 :
    qlt (-6381, 2560) (-2549, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6381, 2560) (-2549, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell004 :
    qlt (-2549, 1024) (-1591, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2549, 1024) (-1591, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell005 :
    qlt (-1591, 640) (-12711, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1591, 640) (-12711, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell006 :
    qlt (-12711, 5120) (-6347, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12711, 5120) (-6347, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell007 :
    qlt (-6347, 2560) (-12677, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6347, 2560) (-12677, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell008 :
    qlt (-12677, 5120) (-633, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12677, 5120) (-633, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell009 :
    qlt (-633, 256) (-12643, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-633, 256) (-12643, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell010 :
    qlt (-12643, 5120) (-6313, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12643, 5120) (-6313, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_044_cell011 :
    qlt (-6313, 2560) (-12609, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6313, 2560) (-12609, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_044 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_044_b = true := by
  simp only [q4F_zneg_044_b, cellsOK, root088_m3_q4F_zneg_044_cell000.1, root088_m3_q4F_zneg_044_cell000.2, root088_m3_q4F_zneg_044_cell001.1, root088_m3_q4F_zneg_044_cell001.2, root088_m3_q4F_zneg_044_cell002.1, root088_m3_q4F_zneg_044_cell002.2, root088_m3_q4F_zneg_044_cell003.1, root088_m3_q4F_zneg_044_cell003.2, root088_m3_q4F_zneg_044_cell004.1, root088_m3_q4F_zneg_044_cell004.2, root088_m3_q4F_zneg_044_cell005.1, root088_m3_q4F_zneg_044_cell005.2, root088_m3_q4F_zneg_044_cell006.1, root088_m3_q4F_zneg_044_cell006.2, root088_m3_q4F_zneg_044_cell007.1, root088_m3_q4F_zneg_044_cell007.2, root088_m3_q4F_zneg_044_cell008.1, root088_m3_q4F_zneg_044_cell008.2, root088_m3_q4F_zneg_044_cell009.1, root088_m3_q4F_zneg_044_cell009.2, root088_m3_q4F_zneg_044_cell010.1, root088_m3_q4F_zneg_044_cell010.2, root088_m3_q4F_zneg_044_cell011.1, root088_m3_q4F_zneg_044_cell011.2, Bool.true_and]

/-- Breakpoints of cells 540..551 of piece `zneg` (q = 4). -/
def q4F_zneg_045_b : List QF := [
  (-12609, 5120), (-787, 320), (-2515, 1024), (-6279, 2560),
  (-12541, 5120), (-3131, 1280), (-12507, 5120), (-1249, 512),
  (-12473, 5120), (-1557, 640), (-12439, 5120), (-6211, 2560),
  (-2481, 1024)]

private theorem root088_m3_q4F_zneg_045_cell000 :
    qlt (-12609, 5120) (-787, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12609, 5120) (-787, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell001 :
    qlt (-787, 320) (-2515, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-787, 320) (-2515, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell002 :
    qlt (-2515, 1024) (-6279, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2515, 1024) (-6279, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell003 :
    qlt (-6279, 2560) (-12541, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6279, 2560) (-12541, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell004 :
    qlt (-12541, 5120) (-3131, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12541, 5120) (-3131, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell005 :
    qlt (-3131, 1280) (-12507, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3131, 1280) (-12507, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell006 :
    qlt (-12507, 5120) (-1249, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12507, 5120) (-1249, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell007 :
    qlt (-1249, 512) (-12473, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1249, 512) (-12473, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell008 :
    qlt (-12473, 5120) (-1557, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12473, 5120) (-1557, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell009 :
    qlt (-1557, 640) (-12439, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1557, 640) (-12439, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell010 :
    qlt (-12439, 5120) (-6211, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12439, 5120) (-6211, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_045_cell011 :
    qlt (-6211, 2560) (-2481, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6211, 2560) (-2481, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_045 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_045_b = true := by
  simp only [q4F_zneg_045_b, cellsOK, root088_m3_q4F_zneg_045_cell000.1, root088_m3_q4F_zneg_045_cell000.2, root088_m3_q4F_zneg_045_cell001.1, root088_m3_q4F_zneg_045_cell001.2, root088_m3_q4F_zneg_045_cell002.1, root088_m3_q4F_zneg_045_cell002.2, root088_m3_q4F_zneg_045_cell003.1, root088_m3_q4F_zneg_045_cell003.2, root088_m3_q4F_zneg_045_cell004.1, root088_m3_q4F_zneg_045_cell004.2, root088_m3_q4F_zneg_045_cell005.1, root088_m3_q4F_zneg_045_cell005.2, root088_m3_q4F_zneg_045_cell006.1, root088_m3_q4F_zneg_045_cell006.2, root088_m3_q4F_zneg_045_cell007.1, root088_m3_q4F_zneg_045_cell007.2, root088_m3_q4F_zneg_045_cell008.1, root088_m3_q4F_zneg_045_cell008.2, root088_m3_q4F_zneg_045_cell009.1, root088_m3_q4F_zneg_045_cell009.2, root088_m3_q4F_zneg_045_cell010.1, root088_m3_q4F_zneg_045_cell010.2, root088_m3_q4F_zneg_045_cell011.1, root088_m3_q4F_zneg_045_cell011.2, Bool.true_and]

/-- Breakpoints of cells 552..563 of piece `zneg` (q = 4). -/
def q4F_zneg_046_b : List QF := [
  (-2481, 1024), (-3097, 1280), (-12371, 5120), (-6177, 2560),
  (-12337, 5120), (-77, 32), (-12303, 5120), (-6143, 2560),
  (-12269, 5120), (-3063, 1280), (-2447, 1024), (-6109, 2560),
  (-12201, 5120)]

private theorem root088_m3_q4F_zneg_046_cell000 :
    qlt (-2481, 1024) (-3097, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2481, 1024) (-3097, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell001 :
    qlt (-3097, 1280) (-12371, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3097, 1280) (-12371, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell002 :
    qlt (-12371, 5120) (-6177, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12371, 5120) (-6177, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell003 :
    qlt (-6177, 2560) (-12337, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6177, 2560) (-12337, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell004 :
    qlt (-12337, 5120) (-77, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12337, 5120) (-77, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell005 :
    qlt (-77, 32) (-12303, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-77, 32) (-12303, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell006 :
    qlt (-12303, 5120) (-6143, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12303, 5120) (-6143, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell007 :
    qlt (-6143, 2560) (-12269, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6143, 2560) (-12269, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell008 :
    qlt (-12269, 5120) (-3063, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12269, 5120) (-3063, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell009 :
    qlt (-3063, 1280) (-2447, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3063, 1280) (-2447, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell010 :
    qlt (-2447, 1024) (-6109, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2447, 1024) (-6109, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_046_cell011 :
    qlt (-6109, 2560) (-12201, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6109, 2560) (-12201, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_046 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_046_b = true := by
  simp only [q4F_zneg_046_b, cellsOK, root088_m3_q4F_zneg_046_cell000.1, root088_m3_q4F_zneg_046_cell000.2, root088_m3_q4F_zneg_046_cell001.1, root088_m3_q4F_zneg_046_cell001.2, root088_m3_q4F_zneg_046_cell002.1, root088_m3_q4F_zneg_046_cell002.2, root088_m3_q4F_zneg_046_cell003.1, root088_m3_q4F_zneg_046_cell003.2, root088_m3_q4F_zneg_046_cell004.1, root088_m3_q4F_zneg_046_cell004.2, root088_m3_q4F_zneg_046_cell005.1, root088_m3_q4F_zneg_046_cell005.2, root088_m3_q4F_zneg_046_cell006.1, root088_m3_q4F_zneg_046_cell006.2, root088_m3_q4F_zneg_046_cell007.1, root088_m3_q4F_zneg_046_cell007.2, root088_m3_q4F_zneg_046_cell008.1, root088_m3_q4F_zneg_046_cell008.2, root088_m3_q4F_zneg_046_cell009.1, root088_m3_q4F_zneg_046_cell009.2, root088_m3_q4F_zneg_046_cell010.1, root088_m3_q4F_zneg_046_cell010.2, root088_m3_q4F_zneg_046_cell011.1, root088_m3_q4F_zneg_046_cell011.2, Bool.true_and]

/-- Breakpoints of cells 564..575 of piece `zneg` (q = 4). -/
def q4F_zneg_047_b : List QF := [
  (-12201, 5120), (-1523, 640), (-12167, 5120), (-1215, 512),
  (-12133, 5120), (-3029, 1280), (-12099, 5120), (-6041, 2560),
  (-2413, 1024), (-753, 320), (-12031, 5120), (-6007, 2560),
  (-11997, 5120)]

private theorem root088_m3_q4F_zneg_047_cell000 :
    qlt (-12201, 5120) (-1523, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12201, 5120) (-1523, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell001 :
    qlt (-1523, 640) (-12167, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1523, 640) (-12167, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell002 :
    qlt (-12167, 5120) (-1215, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12167, 5120) (-1215, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell003 :
    qlt (-1215, 512) (-12133, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1215, 512) (-12133, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell004 :
    qlt (-12133, 5120) (-3029, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12133, 5120) (-3029, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell005 :
    qlt (-3029, 1280) (-12099, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3029, 1280) (-12099, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell006 :
    qlt (-12099, 5120) (-6041, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12099, 5120) (-6041, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell007 :
    qlt (-6041, 2560) (-2413, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6041, 2560) (-2413, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell008 :
    qlt (-2413, 1024) (-753, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2413, 1024) (-753, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell009 :
    qlt (-753, 320) (-12031, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-753, 320) (-12031, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell010 :
    qlt (-12031, 5120) (-6007, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-12031, 5120) (-6007, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_047_cell011 :
    qlt (-6007, 2560) (-11997, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6007, 2560) (-11997, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_047 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_047_b = true := by
  simp only [q4F_zneg_047_b, cellsOK, root088_m3_q4F_zneg_047_cell000.1, root088_m3_q4F_zneg_047_cell000.2, root088_m3_q4F_zneg_047_cell001.1, root088_m3_q4F_zneg_047_cell001.2, root088_m3_q4F_zneg_047_cell002.1, root088_m3_q4F_zneg_047_cell002.2, root088_m3_q4F_zneg_047_cell003.1, root088_m3_q4F_zneg_047_cell003.2, root088_m3_q4F_zneg_047_cell004.1, root088_m3_q4F_zneg_047_cell004.2, root088_m3_q4F_zneg_047_cell005.1, root088_m3_q4F_zneg_047_cell005.2, root088_m3_q4F_zneg_047_cell006.1, root088_m3_q4F_zneg_047_cell006.2, root088_m3_q4F_zneg_047_cell007.1, root088_m3_q4F_zneg_047_cell007.2, root088_m3_q4F_zneg_047_cell008.1, root088_m3_q4F_zneg_047_cell008.2, root088_m3_q4F_zneg_047_cell009.1, root088_m3_q4F_zneg_047_cell009.2, root088_m3_q4F_zneg_047_cell010.1, root088_m3_q4F_zneg_047_cell010.2, root088_m3_q4F_zneg_047_cell011.1, root088_m3_q4F_zneg_047_cell011.2, Bool.true_and]

/-- Breakpoints of cells 576..587 of piece `zneg` (q = 4). -/
def q4F_zneg_048_b : List QF := [
  (-11997, 5120), (-599, 256), (-11963, 5120), (-5973, 2560),
  (-11929, 5120), (-1489, 640), (-2379, 1024), (-5939, 2560),
  (-11861, 5120), (-2961, 1280), (-11827, 5120), (-1181, 512),
  (-11793, 5120)]

private theorem root088_m3_q4F_zneg_048_cell000 :
    qlt (-11997, 5120) (-599, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11997, 5120) (-599, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell001 :
    qlt (-599, 256) (-11963, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-599, 256) (-11963, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell002 :
    qlt (-11963, 5120) (-5973, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11963, 5120) (-5973, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell003 :
    qlt (-5973, 2560) (-11929, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5973, 2560) (-11929, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell004 :
    qlt (-11929, 5120) (-1489, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11929, 5120) (-1489, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell005 :
    qlt (-1489, 640) (-2379, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1489, 640) (-2379, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell006 :
    qlt (-2379, 1024) (-5939, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2379, 1024) (-5939, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell007 :
    qlt (-5939, 2560) (-11861, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5939, 2560) (-11861, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell008 :
    qlt (-11861, 5120) (-2961, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11861, 5120) (-2961, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell009 :
    qlt (-2961, 1280) (-11827, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2961, 1280) (-11827, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell010 :
    qlt (-11827, 5120) (-1181, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11827, 5120) (-1181, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_048_cell011 :
    qlt (-1181, 512) (-11793, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1181, 512) (-11793, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_048 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_048_b = true := by
  simp only [q4F_zneg_048_b, cellsOK, root088_m3_q4F_zneg_048_cell000.1, root088_m3_q4F_zneg_048_cell000.2, root088_m3_q4F_zneg_048_cell001.1, root088_m3_q4F_zneg_048_cell001.2, root088_m3_q4F_zneg_048_cell002.1, root088_m3_q4F_zneg_048_cell002.2, root088_m3_q4F_zneg_048_cell003.1, root088_m3_q4F_zneg_048_cell003.2, root088_m3_q4F_zneg_048_cell004.1, root088_m3_q4F_zneg_048_cell004.2, root088_m3_q4F_zneg_048_cell005.1, root088_m3_q4F_zneg_048_cell005.2, root088_m3_q4F_zneg_048_cell006.1, root088_m3_q4F_zneg_048_cell006.2, root088_m3_q4F_zneg_048_cell007.1, root088_m3_q4F_zneg_048_cell007.2, root088_m3_q4F_zneg_048_cell008.1, root088_m3_q4F_zneg_048_cell008.2, root088_m3_q4F_zneg_048_cell009.1, root088_m3_q4F_zneg_048_cell009.2, root088_m3_q4F_zneg_048_cell010.1, root088_m3_q4F_zneg_048_cell010.2, root088_m3_q4F_zneg_048_cell011.1, root088_m3_q4F_zneg_048_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
