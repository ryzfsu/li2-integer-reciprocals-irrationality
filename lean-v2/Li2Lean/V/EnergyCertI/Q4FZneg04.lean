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

/-- Breakpoints of cells 336..347 of piece `zneg` (q = 4). -/
def q4F_zneg_028_b : List QF := [
  (-16077, 5120), (-803, 256), (-16043, 5120), (-8013, 2560),
  (-16009, 5120), (-1999, 640), (-3195, 1024), (-7979, 2560),
  (-15941, 5120), (-3981, 1280), (-15907, 5120), (-1589, 512),
  (-15873, 5120)]

private theorem root088_m3_q4F_zneg_028_cell000 :
    qlt (-16077, 5120) (-803, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16077, 5120) (-803, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell001 :
    qlt (-803, 256) (-16043, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-803, 256) (-16043, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell002 :
    qlt (-16043, 5120) (-8013, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16043, 5120) (-8013, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell003 :
    qlt (-8013, 2560) (-16009, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8013, 2560) (-16009, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell004 :
    qlt (-16009, 5120) (-1999, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16009, 5120) (-1999, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell005 :
    qlt (-1999, 640) (-3195, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1999, 640) (-3195, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell006 :
    qlt (-3195, 1024) (-7979, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3195, 1024) (-7979, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell007 :
    qlt (-7979, 2560) (-15941, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7979, 2560) (-15941, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell008 :
    qlt (-15941, 5120) (-3981, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15941, 5120) (-3981, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell009 :
    qlt (-3981, 1280) (-15907, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3981, 1280) (-15907, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell010 :
    qlt (-15907, 5120) (-1589, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15907, 5120) (-1589, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_028_cell011 :
    qlt (-1589, 512) (-15873, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1589, 512) (-15873, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_028 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_028_b = true := by
  simp only [q4F_zneg_028_b, cellsOK, root088_m3_q4F_zneg_028_cell000.1, root088_m3_q4F_zneg_028_cell000.2, root088_m3_q4F_zneg_028_cell001.1, root088_m3_q4F_zneg_028_cell001.2, root088_m3_q4F_zneg_028_cell002.1, root088_m3_q4F_zneg_028_cell002.2, root088_m3_q4F_zneg_028_cell003.1, root088_m3_q4F_zneg_028_cell003.2, root088_m3_q4F_zneg_028_cell004.1, root088_m3_q4F_zneg_028_cell004.2, root088_m3_q4F_zneg_028_cell005.1, root088_m3_q4F_zneg_028_cell005.2, root088_m3_q4F_zneg_028_cell006.1, root088_m3_q4F_zneg_028_cell006.2, root088_m3_q4F_zneg_028_cell007.1, root088_m3_q4F_zneg_028_cell007.2, root088_m3_q4F_zneg_028_cell008.1, root088_m3_q4F_zneg_028_cell008.2, root088_m3_q4F_zneg_028_cell009.1, root088_m3_q4F_zneg_028_cell009.2, root088_m3_q4F_zneg_028_cell010.1, root088_m3_q4F_zneg_028_cell010.2, root088_m3_q4F_zneg_028_cell011.1, root088_m3_q4F_zneg_028_cell011.2, Bool.true_and]

/-- Breakpoints of cells 348..359 of piece `zneg` (q = 4). -/
def q4F_zneg_029_b : List QF := [
  (-15873, 5120), (-991, 320), (-15839, 5120), (-7911, 2560),
  (-3161, 1024), (-3947, 1280), (-15771, 5120), (-7877, 2560),
  (-15737, 5120), (-393, 128), (-15703, 5120), (-7843, 2560),
  (-15669, 5120)]

private theorem root088_m3_q4F_zneg_029_cell000 :
    qlt (-15873, 5120) (-991, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15873, 5120) (-991, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell001 :
    qlt (-991, 320) (-15839, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-991, 320) (-15839, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell002 :
    qlt (-15839, 5120) (-7911, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15839, 5120) (-7911, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell003 :
    qlt (-7911, 2560) (-3161, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7911, 2560) (-3161, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell004 :
    qlt (-3161, 1024) (-3947, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3161, 1024) (-3947, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell005 :
    qlt (-3947, 1280) (-15771, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3947, 1280) (-15771, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell006 :
    qlt (-15771, 5120) (-7877, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15771, 5120) (-7877, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell007 :
    qlt (-7877, 2560) (-15737, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7877, 2560) (-15737, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell008 :
    qlt (-15737, 5120) (-393, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15737, 5120) (-393, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell009 :
    qlt (-393, 128) (-15703, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-393, 128) (-15703, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell010 :
    qlt (-15703, 5120) (-7843, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15703, 5120) (-7843, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_029_cell011 :
    qlt (-7843, 2560) (-15669, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7843, 2560) (-15669, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_029 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_029_b = true := by
  simp only [q4F_zneg_029_b, cellsOK, root088_m3_q4F_zneg_029_cell000.1, root088_m3_q4F_zneg_029_cell000.2, root088_m3_q4F_zneg_029_cell001.1, root088_m3_q4F_zneg_029_cell001.2, root088_m3_q4F_zneg_029_cell002.1, root088_m3_q4F_zneg_029_cell002.2, root088_m3_q4F_zneg_029_cell003.1, root088_m3_q4F_zneg_029_cell003.2, root088_m3_q4F_zneg_029_cell004.1, root088_m3_q4F_zneg_029_cell004.2, root088_m3_q4F_zneg_029_cell005.1, root088_m3_q4F_zneg_029_cell005.2, root088_m3_q4F_zneg_029_cell006.1, root088_m3_q4F_zneg_029_cell006.2, root088_m3_q4F_zneg_029_cell007.1, root088_m3_q4F_zneg_029_cell007.2, root088_m3_q4F_zneg_029_cell008.1, root088_m3_q4F_zneg_029_cell008.2, root088_m3_q4F_zneg_029_cell009.1, root088_m3_q4F_zneg_029_cell009.2, root088_m3_q4F_zneg_029_cell010.1, root088_m3_q4F_zneg_029_cell010.2, root088_m3_q4F_zneg_029_cell011.1, root088_m3_q4F_zneg_029_cell011.2, Bool.true_and]

/-- Breakpoints of cells 360..371 of piece `zneg` (q = 4). -/
def q4F_zneg_030_b : List QF := [
  (-15669, 5120), (-3913, 1280), (-3127, 1024), (-7809, 2560),
  (-15601, 5120), (-487, 160), (-15567, 5120), (-1555, 512),
  (-15533, 5120), (-3879, 1280), (-15499, 5120), (-7741, 2560),
  (-3093, 1024)]

private theorem root088_m3_q4F_zneg_030_cell000 :
    qlt (-15669, 5120) (-3913, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15669, 5120) (-3913, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell001 :
    qlt (-3913, 1280) (-3127, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3913, 1280) (-3127, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell002 :
    qlt (-3127, 1024) (-7809, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3127, 1024) (-7809, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell003 :
    qlt (-7809, 2560) (-15601, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7809, 2560) (-15601, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell004 :
    qlt (-15601, 5120) (-487, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15601, 5120) (-487, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell005 :
    qlt (-487, 160) (-15567, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-487, 160) (-15567, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell006 :
    qlt (-15567, 5120) (-1555, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15567, 5120) (-1555, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell007 :
    qlt (-1555, 512) (-15533, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1555, 512) (-15533, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell008 :
    qlt (-15533, 5120) (-3879, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15533, 5120) (-3879, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell009 :
    qlt (-3879, 1280) (-15499, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3879, 1280) (-15499, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell010 :
    qlt (-15499, 5120) (-7741, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15499, 5120) (-7741, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_030_cell011 :
    qlt (-7741, 2560) (-3093, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7741, 2560) (-3093, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_030 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_030_b = true := by
  simp only [q4F_zneg_030_b, cellsOK, root088_m3_q4F_zneg_030_cell000.1, root088_m3_q4F_zneg_030_cell000.2, root088_m3_q4F_zneg_030_cell001.1, root088_m3_q4F_zneg_030_cell001.2, root088_m3_q4F_zneg_030_cell002.1, root088_m3_q4F_zneg_030_cell002.2, root088_m3_q4F_zneg_030_cell003.1, root088_m3_q4F_zneg_030_cell003.2, root088_m3_q4F_zneg_030_cell004.1, root088_m3_q4F_zneg_030_cell004.2, root088_m3_q4F_zneg_030_cell005.1, root088_m3_q4F_zneg_030_cell005.2, root088_m3_q4F_zneg_030_cell006.1, root088_m3_q4F_zneg_030_cell006.2, root088_m3_q4F_zneg_030_cell007.1, root088_m3_q4F_zneg_030_cell007.2, root088_m3_q4F_zneg_030_cell008.1, root088_m3_q4F_zneg_030_cell008.2, root088_m3_q4F_zneg_030_cell009.1, root088_m3_q4F_zneg_030_cell009.2, root088_m3_q4F_zneg_030_cell010.1, root088_m3_q4F_zneg_030_cell010.2, root088_m3_q4F_zneg_030_cell011.1, root088_m3_q4F_zneg_030_cell011.2, Bool.true_and]

/-- Breakpoints of cells 372..383 of piece `zneg` (q = 4). -/
def q4F_zneg_031_b : List QF := [
  (-3093, 1024), (-1931, 640), (-15431, 5120), (-7707, 2560),
  (-15397, 5120), (-769, 256), (-15363, 5120), (-7673, 2560),
  (-15329, 5120), (-957, 320), (-3059, 1024), (-7639, 2560),
  (-15261, 5120)]

private theorem root088_m3_q4F_zneg_031_cell000 :
    qlt (-3093, 1024) (-1931, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3093, 1024) (-1931, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell001 :
    qlt (-1931, 640) (-15431, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1931, 640) (-15431, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell002 :
    qlt (-15431, 5120) (-7707, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15431, 5120) (-7707, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell003 :
    qlt (-7707, 2560) (-15397, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7707, 2560) (-15397, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell004 :
    qlt (-15397, 5120) (-769, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15397, 5120) (-769, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell005 :
    qlt (-769, 256) (-15363, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-769, 256) (-15363, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell006 :
    qlt (-15363, 5120) (-7673, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15363, 5120) (-7673, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell007 :
    qlt (-7673, 2560) (-15329, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7673, 2560) (-15329, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell008 :
    qlt (-15329, 5120) (-957, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15329, 5120) (-957, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell009 :
    qlt (-957, 320) (-3059, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-957, 320) (-3059, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell010 :
    qlt (-3059, 1024) (-7639, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3059, 1024) (-7639, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_031_cell011 :
    qlt (-7639, 2560) (-15261, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7639, 2560) (-15261, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_031 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_031_b = true := by
  simp only [q4F_zneg_031_b, cellsOK, root088_m3_q4F_zneg_031_cell000.1, root088_m3_q4F_zneg_031_cell000.2, root088_m3_q4F_zneg_031_cell001.1, root088_m3_q4F_zneg_031_cell001.2, root088_m3_q4F_zneg_031_cell002.1, root088_m3_q4F_zneg_031_cell002.2, root088_m3_q4F_zneg_031_cell003.1, root088_m3_q4F_zneg_031_cell003.2, root088_m3_q4F_zneg_031_cell004.1, root088_m3_q4F_zneg_031_cell004.2, root088_m3_q4F_zneg_031_cell005.1, root088_m3_q4F_zneg_031_cell005.2, root088_m3_q4F_zneg_031_cell006.1, root088_m3_q4F_zneg_031_cell006.2, root088_m3_q4F_zneg_031_cell007.1, root088_m3_q4F_zneg_031_cell007.2, root088_m3_q4F_zneg_031_cell008.1, root088_m3_q4F_zneg_031_cell008.2, root088_m3_q4F_zneg_031_cell009.1, root088_m3_q4F_zneg_031_cell009.2, root088_m3_q4F_zneg_031_cell010.1, root088_m3_q4F_zneg_031_cell010.2, root088_m3_q4F_zneg_031_cell011.1, root088_m3_q4F_zneg_031_cell011.2, Bool.true_and]

/-- Breakpoints of cells 384..395 of piece `zneg` (q = 4). -/
def q4F_zneg_032_b : List QF := [
  (-15261, 5120), (-3811, 1280), (-15227, 5120), (-1521, 512),
  (-15193, 5120), (-1897, 640), (-15159, 5120), (-7571, 2560),
  (-3025, 1024), (-3777, 1280), (-15091, 5120), (-7537, 2560),
  (-15057, 5120)]

private theorem root088_m3_q4F_zneg_032_cell000 :
    qlt (-15261, 5120) (-3811, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15261, 5120) (-3811, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell001 :
    qlt (-3811, 1280) (-15227, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3811, 1280) (-15227, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell002 :
    qlt (-15227, 5120) (-1521, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15227, 5120) (-1521, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell003 :
    qlt (-1521, 512) (-15193, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1521, 512) (-15193, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell004 :
    qlt (-15193, 5120) (-1897, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15193, 5120) (-1897, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell005 :
    qlt (-1897, 640) (-15159, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1897, 640) (-15159, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell006 :
    qlt (-15159, 5120) (-7571, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15159, 5120) (-7571, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell007 :
    qlt (-7571, 2560) (-3025, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7571, 2560) (-3025, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell008 :
    qlt (-3025, 1024) (-3777, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3025, 1024) (-3777, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell009 :
    qlt (-3777, 1280) (-15091, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3777, 1280) (-15091, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell010 :
    qlt (-15091, 5120) (-7537, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15091, 5120) (-7537, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_032_cell011 :
    qlt (-7537, 2560) (-15057, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7537, 2560) (-15057, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_032 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_032_b = true := by
  simp only [q4F_zneg_032_b, cellsOK, root088_m3_q4F_zneg_032_cell000.1, root088_m3_q4F_zneg_032_cell000.2, root088_m3_q4F_zneg_032_cell001.1, root088_m3_q4F_zneg_032_cell001.2, root088_m3_q4F_zneg_032_cell002.1, root088_m3_q4F_zneg_032_cell002.2, root088_m3_q4F_zneg_032_cell003.1, root088_m3_q4F_zneg_032_cell003.2, root088_m3_q4F_zneg_032_cell004.1, root088_m3_q4F_zneg_032_cell004.2, root088_m3_q4F_zneg_032_cell005.1, root088_m3_q4F_zneg_032_cell005.2, root088_m3_q4F_zneg_032_cell006.1, root088_m3_q4F_zneg_032_cell006.2, root088_m3_q4F_zneg_032_cell007.1, root088_m3_q4F_zneg_032_cell007.2, root088_m3_q4F_zneg_032_cell008.1, root088_m3_q4F_zneg_032_cell008.2, root088_m3_q4F_zneg_032_cell009.1, root088_m3_q4F_zneg_032_cell009.2, root088_m3_q4F_zneg_032_cell010.1, root088_m3_q4F_zneg_032_cell010.2, root088_m3_q4F_zneg_032_cell011.1, root088_m3_q4F_zneg_032_cell011.2, Bool.true_and]

/-- Breakpoints of cells 396..407 of piece `zneg` (q = 4). -/
def q4F_zneg_033_b : List QF := [
  (-15057, 5120), (-47, 16), (-15023, 5120), (-7503, 2560),
  (-14989, 5120), (-3743, 1280), (-2991, 1024), (-7469, 2560),
  (-14921, 5120), (-1863, 640), (-14887, 5120), (-1487, 512),
  (-14853, 5120)]

private theorem root088_m3_q4F_zneg_033_cell000 :
    qlt (-15057, 5120) (-47, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15057, 5120) (-47, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell001 :
    qlt (-47, 16) (-15023, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-47, 16) (-15023, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell002 :
    qlt (-15023, 5120) (-7503, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15023, 5120) (-7503, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell003 :
    qlt (-7503, 2560) (-14989, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7503, 2560) (-14989, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell004 :
    qlt (-14989, 5120) (-3743, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14989, 5120) (-3743, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell005 :
    qlt (-3743, 1280) (-2991, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3743, 1280) (-2991, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell006 :
    qlt (-2991, 1024) (-7469, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2991, 1024) (-7469, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell007 :
    qlt (-7469, 2560) (-14921, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7469, 2560) (-14921, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell008 :
    qlt (-14921, 5120) (-1863, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14921, 5120) (-1863, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell009 :
    qlt (-1863, 640) (-14887, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1863, 640) (-14887, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell010 :
    qlt (-14887, 5120) (-1487, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14887, 5120) (-1487, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_033_cell011 :
    qlt (-1487, 512) (-14853, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1487, 512) (-14853, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_033 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_033_b = true := by
  simp only [q4F_zneg_033_b, cellsOK, root088_m3_q4F_zneg_033_cell000.1, root088_m3_q4F_zneg_033_cell000.2, root088_m3_q4F_zneg_033_cell001.1, root088_m3_q4F_zneg_033_cell001.2, root088_m3_q4F_zneg_033_cell002.1, root088_m3_q4F_zneg_033_cell002.2, root088_m3_q4F_zneg_033_cell003.1, root088_m3_q4F_zneg_033_cell003.2, root088_m3_q4F_zneg_033_cell004.1, root088_m3_q4F_zneg_033_cell004.2, root088_m3_q4F_zneg_033_cell005.1, root088_m3_q4F_zneg_033_cell005.2, root088_m3_q4F_zneg_033_cell006.1, root088_m3_q4F_zneg_033_cell006.2, root088_m3_q4F_zneg_033_cell007.1, root088_m3_q4F_zneg_033_cell007.2, root088_m3_q4F_zneg_033_cell008.1, root088_m3_q4F_zneg_033_cell008.2, root088_m3_q4F_zneg_033_cell009.1, root088_m3_q4F_zneg_033_cell009.2, root088_m3_q4F_zneg_033_cell010.1, root088_m3_q4F_zneg_033_cell010.2, root088_m3_q4F_zneg_033_cell011.1, root088_m3_q4F_zneg_033_cell011.2, Bool.true_and]

/-- Breakpoints of cells 408..419 of piece `zneg` (q = 4). -/
def q4F_zneg_034_b : List QF := [
  (-14853, 5120), (-3709, 1280), (-14819, 5120), (-7401, 2560),
  (-2957, 1024), (-923, 320), (-14751, 5120), (-7367, 2560),
  (-14717, 5120), (-735, 256), (-14683, 5120), (-7333, 2560),
  (-14649, 5120)]

private theorem root088_m3_q4F_zneg_034_cell000 :
    qlt (-14853, 5120) (-3709, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14853, 5120) (-3709, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell001 :
    qlt (-3709, 1280) (-14819, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3709, 1280) (-14819, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell002 :
    qlt (-14819, 5120) (-7401, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14819, 5120) (-7401, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell003 :
    qlt (-7401, 2560) (-2957, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7401, 2560) (-2957, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell004 :
    qlt (-2957, 1024) (-923, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2957, 1024) (-923, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell005 :
    qlt (-923, 320) (-14751, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-923, 320) (-14751, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell006 :
    qlt (-14751, 5120) (-7367, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14751, 5120) (-7367, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell007 :
    qlt (-7367, 2560) (-14717, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7367, 2560) (-14717, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell008 :
    qlt (-14717, 5120) (-735, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14717, 5120) (-735, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell009 :
    qlt (-735, 256) (-14683, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-735, 256) (-14683, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell010 :
    qlt (-14683, 5120) (-7333, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14683, 5120) (-7333, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_034_cell011 :
    qlt (-7333, 2560) (-14649, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7333, 2560) (-14649, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_034 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_034_b = true := by
  simp only [q4F_zneg_034_b, cellsOK, root088_m3_q4F_zneg_034_cell000.1, root088_m3_q4F_zneg_034_cell000.2, root088_m3_q4F_zneg_034_cell001.1, root088_m3_q4F_zneg_034_cell001.2, root088_m3_q4F_zneg_034_cell002.1, root088_m3_q4F_zneg_034_cell002.2, root088_m3_q4F_zneg_034_cell003.1, root088_m3_q4F_zneg_034_cell003.2, root088_m3_q4F_zneg_034_cell004.1, root088_m3_q4F_zneg_034_cell004.2, root088_m3_q4F_zneg_034_cell005.1, root088_m3_q4F_zneg_034_cell005.2, root088_m3_q4F_zneg_034_cell006.1, root088_m3_q4F_zneg_034_cell006.2, root088_m3_q4F_zneg_034_cell007.1, root088_m3_q4F_zneg_034_cell007.2, root088_m3_q4F_zneg_034_cell008.1, root088_m3_q4F_zneg_034_cell008.2, root088_m3_q4F_zneg_034_cell009.1, root088_m3_q4F_zneg_034_cell009.2, root088_m3_q4F_zneg_034_cell010.1, root088_m3_q4F_zneg_034_cell010.2, root088_m3_q4F_zneg_034_cell011.1, root088_m3_q4F_zneg_034_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
