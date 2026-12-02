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

/-- Breakpoints of cells 504..515 of piece `zneg` (q = 2). -/
def q2F_zneg_042_b : List QF := [
  (-239, 256), (-2383, 2560), (-297, 320), (-2369, 2560),
  (-1181, 1280), (-471, 512), (-587, 640), (-2341, 2560),
  (-1167, 1280), (-2327, 2560), (-29, 32), (-2313, 2560),
  (-1153, 1280)]

private theorem root088_m3_q2F_zneg_042_cell000 :
    qlt (-239, 256) (-2383, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-239, 256) (-2383, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell001 :
    qlt (-2383, 2560) (-297, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2383, 2560) (-297, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell002 :
    qlt (-297, 320) (-2369, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-297, 320) (-2369, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell003 :
    qlt (-2369, 2560) (-1181, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2369, 2560) (-1181, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell004 :
    qlt (-1181, 1280) (-471, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1181, 1280) (-471, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell005 :
    qlt (-471, 512) (-587, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-471, 512) (-587, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell006 :
    qlt (-587, 640) (-2341, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-587, 640) (-2341, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell007 :
    qlt (-2341, 2560) (-1167, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2341, 2560) (-1167, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell008 :
    qlt (-1167, 1280) (-2327, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1167, 1280) (-2327, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell009 :
    qlt (-2327, 2560) (-29, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2327, 2560) (-29, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell010 :
    qlt (-29, 32) (-2313, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-29, 32) (-2313, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_042_cell011 :
    qlt (-2313, 2560) (-1153, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2313, 2560) (-1153, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_042 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_042_b = true := by
  simp only [q2F_zneg_042_b, cellsOK, root088_m3_q2F_zneg_042_cell000.1, root088_m3_q2F_zneg_042_cell000.2, root088_m3_q2F_zneg_042_cell001.1, root088_m3_q2F_zneg_042_cell001.2, root088_m3_q2F_zneg_042_cell002.1, root088_m3_q2F_zneg_042_cell002.2, root088_m3_q2F_zneg_042_cell003.1, root088_m3_q2F_zneg_042_cell003.2, root088_m3_q2F_zneg_042_cell004.1, root088_m3_q2F_zneg_042_cell004.2, root088_m3_q2F_zneg_042_cell005.1, root088_m3_q2F_zneg_042_cell005.2, root088_m3_q2F_zneg_042_cell006.1, root088_m3_q2F_zneg_042_cell006.2, root088_m3_q2F_zneg_042_cell007.1, root088_m3_q2F_zneg_042_cell007.2, root088_m3_q2F_zneg_042_cell008.1, root088_m3_q2F_zneg_042_cell008.2, root088_m3_q2F_zneg_042_cell009.1, root088_m3_q2F_zneg_042_cell009.2, root088_m3_q2F_zneg_042_cell010.1, root088_m3_q2F_zneg_042_cell010.2, root088_m3_q2F_zneg_042_cell011.1, root088_m3_q2F_zneg_042_cell011.2, Bool.true_and]

/-- Breakpoints of cells 516..527 of piece `zneg` (q = 2). -/
def q2F_zneg_043_b : List QF := [
  (-1153, 1280), (-2299, 2560), (-573, 640), (-457, 512),
  (-1139, 1280), (-2271, 2560), (-283, 320), (-2257, 2560),
  (-225, 256), (-2243, 2560), (-559, 640), (-2229, 2560),
  (-1111, 1280)]

private theorem root088_m3_q2F_zneg_043_cell000 :
    qlt (-1153, 1280) (-2299, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1153, 1280) (-2299, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell001 :
    qlt (-2299, 2560) (-573, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2299, 2560) (-573, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell002 :
    qlt (-573, 640) (-457, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-573, 640) (-457, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell003 :
    qlt (-457, 512) (-1139, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-457, 512) (-1139, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell004 :
    qlt (-1139, 1280) (-2271, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1139, 1280) (-2271, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell005 :
    qlt (-2271, 2560) (-283, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2271, 2560) (-283, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell006 :
    qlt (-283, 320) (-2257, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-283, 320) (-2257, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell007 :
    qlt (-2257, 2560) (-225, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2257, 2560) (-225, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell008 :
    qlt (-225, 256) (-2243, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-225, 256) (-2243, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell009 :
    qlt (-2243, 2560) (-559, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2243, 2560) (-559, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell010 :
    qlt (-559, 640) (-2229, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-559, 640) (-2229, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_043_cell011 :
    qlt (-2229, 2560) (-1111, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2229, 2560) (-1111, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_043 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_043_b = true := by
  simp only [q2F_zneg_043_b, cellsOK, root088_m3_q2F_zneg_043_cell000.1, root088_m3_q2F_zneg_043_cell000.2, root088_m3_q2F_zneg_043_cell001.1, root088_m3_q2F_zneg_043_cell001.2, root088_m3_q2F_zneg_043_cell002.1, root088_m3_q2F_zneg_043_cell002.2, root088_m3_q2F_zneg_043_cell003.1, root088_m3_q2F_zneg_043_cell003.2, root088_m3_q2F_zneg_043_cell004.1, root088_m3_q2F_zneg_043_cell004.2, root088_m3_q2F_zneg_043_cell005.1, root088_m3_q2F_zneg_043_cell005.2, root088_m3_q2F_zneg_043_cell006.1, root088_m3_q2F_zneg_043_cell006.2, root088_m3_q2F_zneg_043_cell007.1, root088_m3_q2F_zneg_043_cell007.2, root088_m3_q2F_zneg_043_cell008.1, root088_m3_q2F_zneg_043_cell008.2, root088_m3_q2F_zneg_043_cell009.1, root088_m3_q2F_zneg_043_cell009.2, root088_m3_q2F_zneg_043_cell010.1, root088_m3_q2F_zneg_043_cell010.2, root088_m3_q2F_zneg_043_cell011.1, root088_m3_q2F_zneg_043_cell011.2, Bool.true_and]

/-- Breakpoints of cells 528..539 of piece `zneg` (q = 2). -/
def q2F_zneg_044_b : List QF := [
  (-1111, 1280), (-443, 512), (-69, 80), (-2201, 2560),
  (-1097, 1280), (-2187, 2560), (-109, 128), (-2173, 2560),
  (-1083, 1280), (-2159, 2560), (-269, 320), (-429, 512),
  (-1069, 1280)]

private theorem root088_m3_q2F_zneg_044_cell000 :
    qlt (-1111, 1280) (-443, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1111, 1280) (-443, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell001 :
    qlt (-443, 512) (-69, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-443, 512) (-69, 80)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell002 :
    qlt (-69, 80) (-2201, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-69, 80) (-2201, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell003 :
    qlt (-2201, 2560) (-1097, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2201, 2560) (-1097, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell004 :
    qlt (-1097, 1280) (-2187, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1097, 1280) (-2187, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell005 :
    qlt (-2187, 2560) (-109, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2187, 2560) (-109, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell006 :
    qlt (-109, 128) (-2173, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-109, 128) (-2173, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell007 :
    qlt (-2173, 2560) (-1083, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2173, 2560) (-1083, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell008 :
    qlt (-1083, 1280) (-2159, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1083, 1280) (-2159, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell009 :
    qlt (-2159, 2560) (-269, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2159, 2560) (-269, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell010 :
    qlt (-269, 320) (-429, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-269, 320) (-429, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_044_cell011 :
    qlt (-429, 512) (-1069, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-429, 512) (-1069, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_044 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_044_b = true := by
  simp only [q2F_zneg_044_b, cellsOK, root088_m3_q2F_zneg_044_cell000.1, root088_m3_q2F_zneg_044_cell000.2, root088_m3_q2F_zneg_044_cell001.1, root088_m3_q2F_zneg_044_cell001.2, root088_m3_q2F_zneg_044_cell002.1, root088_m3_q2F_zneg_044_cell002.2, root088_m3_q2F_zneg_044_cell003.1, root088_m3_q2F_zneg_044_cell003.2, root088_m3_q2F_zneg_044_cell004.1, root088_m3_q2F_zneg_044_cell004.2, root088_m3_q2F_zneg_044_cell005.1, root088_m3_q2F_zneg_044_cell005.2, root088_m3_q2F_zneg_044_cell006.1, root088_m3_q2F_zneg_044_cell006.2, root088_m3_q2F_zneg_044_cell007.1, root088_m3_q2F_zneg_044_cell007.2, root088_m3_q2F_zneg_044_cell008.1, root088_m3_q2F_zneg_044_cell008.2, root088_m3_q2F_zneg_044_cell009.1, root088_m3_q2F_zneg_044_cell009.2, root088_m3_q2F_zneg_044_cell010.1, root088_m3_q2F_zneg_044_cell010.2, root088_m3_q2F_zneg_044_cell011.1, root088_m3_q2F_zneg_044_cell011.2, Bool.true_and]

/-- Breakpoints of cells 540..551 of piece `zneg` (q = 2). -/
def q2F_zneg_045_b : List QF := [
  (-1069, 1280), (-2131, 2560), (-531, 640), (-2117, 2560),
  (-211, 256), (-2103, 2560), (-131, 160), (-2089, 2560),
  (-1041, 1280), (-415, 512), (-517, 640), (-2061, 2560),
  (-1027, 1280)]

private theorem root088_m3_q2F_zneg_045_cell000 :
    qlt (-1069, 1280) (-2131, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1069, 1280) (-2131, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell001 :
    qlt (-2131, 2560) (-531, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2131, 2560) (-531, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell002 :
    qlt (-531, 640) (-2117, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-531, 640) (-2117, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell003 :
    qlt (-2117, 2560) (-211, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2117, 2560) (-211, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell004 :
    qlt (-211, 256) (-2103, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-211, 256) (-2103, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell005 :
    qlt (-2103, 2560) (-131, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2103, 2560) (-131, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell006 :
    qlt (-131, 160) (-2089, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-131, 160) (-2089, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell007 :
    qlt (-2089, 2560) (-1041, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2089, 2560) (-1041, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell008 :
    qlt (-1041, 1280) (-415, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1041, 1280) (-415, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell009 :
    qlt (-415, 512) (-517, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-415, 512) (-517, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell010 :
    qlt (-517, 640) (-2061, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-517, 640) (-2061, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_045_cell011 :
    qlt (-2061, 2560) (-1027, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2061, 2560) (-1027, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_045 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_045_b = true := by
  simp only [q2F_zneg_045_b, cellsOK, root088_m3_q2F_zneg_045_cell000.1, root088_m3_q2F_zneg_045_cell000.2, root088_m3_q2F_zneg_045_cell001.1, root088_m3_q2F_zneg_045_cell001.2, root088_m3_q2F_zneg_045_cell002.1, root088_m3_q2F_zneg_045_cell002.2, root088_m3_q2F_zneg_045_cell003.1, root088_m3_q2F_zneg_045_cell003.2, root088_m3_q2F_zneg_045_cell004.1, root088_m3_q2F_zneg_045_cell004.2, root088_m3_q2F_zneg_045_cell005.1, root088_m3_q2F_zneg_045_cell005.2, root088_m3_q2F_zneg_045_cell006.1, root088_m3_q2F_zneg_045_cell006.2, root088_m3_q2F_zneg_045_cell007.1, root088_m3_q2F_zneg_045_cell007.2, root088_m3_q2F_zneg_045_cell008.1, root088_m3_q2F_zneg_045_cell008.2, root088_m3_q2F_zneg_045_cell009.1, root088_m3_q2F_zneg_045_cell009.2, root088_m3_q2F_zneg_045_cell010.1, root088_m3_q2F_zneg_045_cell010.2, root088_m3_q2F_zneg_045_cell011.1, root088_m3_q2F_zneg_045_cell011.2, Bool.true_and]

/-- Breakpoints of cells 552..563 of piece `zneg` (q = 2). -/
def q2F_zneg_046_b : List QF := [
  (-1027, 1280), (-2047, 2560), (-51, 64), (-2033, 2560),
  (-1013, 1280), (-2019, 2560), (-503, 640), (-401, 512),
  (-999, 1280), (-1991, 2560), (-31, 40), (-1977, 2560),
  (-197, 256)]

private theorem root088_m3_q2F_zneg_046_cell000 :
    qlt (-1027, 1280) (-2047, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1027, 1280) (-2047, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell001 :
    qlt (-2047, 2560) (-51, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2047, 2560) (-51, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell002 :
    qlt (-51, 64) (-2033, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-51, 64) (-2033, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell003 :
    qlt (-2033, 2560) (-1013, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2033, 2560) (-1013, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell004 :
    qlt (-1013, 1280) (-2019, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1013, 1280) (-2019, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell005 :
    qlt (-2019, 2560) (-503, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2019, 2560) (-503, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell006 :
    qlt (-503, 640) (-401, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-503, 640) (-401, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell007 :
    qlt (-401, 512) (-999, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-401, 512) (-999, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell008 :
    qlt (-999, 1280) (-1991, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-999, 1280) (-1991, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell009 :
    qlt (-1991, 2560) (-31, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1991, 2560) (-31, 40)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell010 :
    qlt (-31, 40) (-1977, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-31, 40) (-1977, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_046_cell011 :
    qlt (-1977, 2560) (-197, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1977, 2560) (-197, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_046 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_046_b = true := by
  simp only [q2F_zneg_046_b, cellsOK, root088_m3_q2F_zneg_046_cell000.1, root088_m3_q2F_zneg_046_cell000.2, root088_m3_q2F_zneg_046_cell001.1, root088_m3_q2F_zneg_046_cell001.2, root088_m3_q2F_zneg_046_cell002.1, root088_m3_q2F_zneg_046_cell002.2, root088_m3_q2F_zneg_046_cell003.1, root088_m3_q2F_zneg_046_cell003.2, root088_m3_q2F_zneg_046_cell004.1, root088_m3_q2F_zneg_046_cell004.2, root088_m3_q2F_zneg_046_cell005.1, root088_m3_q2F_zneg_046_cell005.2, root088_m3_q2F_zneg_046_cell006.1, root088_m3_q2F_zneg_046_cell006.2, root088_m3_q2F_zneg_046_cell007.1, root088_m3_q2F_zneg_046_cell007.2, root088_m3_q2F_zneg_046_cell008.1, root088_m3_q2F_zneg_046_cell008.2, root088_m3_q2F_zneg_046_cell009.1, root088_m3_q2F_zneg_046_cell009.2, root088_m3_q2F_zneg_046_cell010.1, root088_m3_q2F_zneg_046_cell010.2, root088_m3_q2F_zneg_046_cell011.1, root088_m3_q2F_zneg_046_cell011.2, Bool.true_and]

/-- Breakpoints of cells 564..575 of piece `zneg` (q = 2). -/
def q2F_zneg_047_b : List QF := [
  (-197, 256), (-1963, 2560), (-489, 640), (-1949, 2560),
  (-971, 1280), (-387, 512), (-241, 320), (-1921, 2560),
  (-957, 1280), (-1907, 2560), (-95, 128), (-1893, 2560),
  (-943, 1280)]

private theorem root088_m3_q2F_zneg_047_cell000 :
    qlt (-197, 256) (-1963, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-197, 256) (-1963, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell001 :
    qlt (-1963, 2560) (-489, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1963, 2560) (-489, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell002 :
    qlt (-489, 640) (-1949, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-489, 640) (-1949, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell003 :
    qlt (-1949, 2560) (-971, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1949, 2560) (-971, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell004 :
    qlt (-971, 1280) (-387, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-971, 1280) (-387, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell005 :
    qlt (-387, 512) (-241, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-387, 512) (-241, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell006 :
    qlt (-241, 320) (-1921, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-241, 320) (-1921, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell007 :
    qlt (-1921, 2560) (-957, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1921, 2560) (-957, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell008 :
    qlt (-957, 1280) (-1907, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-957, 1280) (-1907, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell009 :
    qlt (-1907, 2560) (-95, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1907, 2560) (-95, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell010 :
    qlt (-95, 128) (-1893, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-95, 128) (-1893, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_047_cell011 :
    qlt (-1893, 2560) (-943, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1893, 2560) (-943, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_047 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_047_b = true := by
  simp only [q2F_zneg_047_b, cellsOK, root088_m3_q2F_zneg_047_cell000.1, root088_m3_q2F_zneg_047_cell000.2, root088_m3_q2F_zneg_047_cell001.1, root088_m3_q2F_zneg_047_cell001.2, root088_m3_q2F_zneg_047_cell002.1, root088_m3_q2F_zneg_047_cell002.2, root088_m3_q2F_zneg_047_cell003.1, root088_m3_q2F_zneg_047_cell003.2, root088_m3_q2F_zneg_047_cell004.1, root088_m3_q2F_zneg_047_cell004.2, root088_m3_q2F_zneg_047_cell005.1, root088_m3_q2F_zneg_047_cell005.2, root088_m3_q2F_zneg_047_cell006.1, root088_m3_q2F_zneg_047_cell006.2, root088_m3_q2F_zneg_047_cell007.1, root088_m3_q2F_zneg_047_cell007.2, root088_m3_q2F_zneg_047_cell008.1, root088_m3_q2F_zneg_047_cell008.2, root088_m3_q2F_zneg_047_cell009.1, root088_m3_q2F_zneg_047_cell009.2, root088_m3_q2F_zneg_047_cell010.1, root088_m3_q2F_zneg_047_cell010.2, root088_m3_q2F_zneg_047_cell011.1, root088_m3_q2F_zneg_047_cell011.2, Bool.true_and]

/-- Breakpoints of cells 576..587 of piece `zneg` (q = 2). -/
def q2F_zneg_048_b : List QF := [
  (-943, 1280), (-1879, 2560), (-117, 160), (-373, 512),
  (-929, 1280), (-1851, 2560), (-461, 640), (-1837, 2560),
  (-183, 256), (-1823, 2560), (-227, 320), (-1809, 2560),
  (-901, 1280)]

private theorem root088_m3_q2F_zneg_048_cell000 :
    qlt (-943, 1280) (-1879, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-943, 1280) (-1879, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell001 :
    qlt (-1879, 2560) (-117, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1879, 2560) (-117, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell002 :
    qlt (-117, 160) (-373, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-117, 160) (-373, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell003 :
    qlt (-373, 512) (-929, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-373, 512) (-929, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell004 :
    qlt (-929, 1280) (-1851, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-929, 1280) (-1851, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell005 :
    qlt (-1851, 2560) (-461, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1851, 2560) (-461, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell006 :
    qlt (-461, 640) (-1837, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-461, 640) (-1837, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell007 :
    qlt (-1837, 2560) (-183, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1837, 2560) (-183, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell008 :
    qlt (-183, 256) (-1823, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-183, 256) (-1823, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell009 :
    qlt (-1823, 2560) (-227, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1823, 2560) (-227, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell010 :
    qlt (-227, 320) (-1809, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-227, 320) (-1809, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_048_cell011 :
    qlt (-1809, 2560) (-901, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1809, 2560) (-901, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_048 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_048_b = true := by
  simp only [q2F_zneg_048_b, cellsOK, root088_m3_q2F_zneg_048_cell000.1, root088_m3_q2F_zneg_048_cell000.2, root088_m3_q2F_zneg_048_cell001.1, root088_m3_q2F_zneg_048_cell001.2, root088_m3_q2F_zneg_048_cell002.1, root088_m3_q2F_zneg_048_cell002.2, root088_m3_q2F_zneg_048_cell003.1, root088_m3_q2F_zneg_048_cell003.2, root088_m3_q2F_zneg_048_cell004.1, root088_m3_q2F_zneg_048_cell004.2, root088_m3_q2F_zneg_048_cell005.1, root088_m3_q2F_zneg_048_cell005.2, root088_m3_q2F_zneg_048_cell006.1, root088_m3_q2F_zneg_048_cell006.2, root088_m3_q2F_zneg_048_cell007.1, root088_m3_q2F_zneg_048_cell007.2, root088_m3_q2F_zneg_048_cell008.1, root088_m3_q2F_zneg_048_cell008.2, root088_m3_q2F_zneg_048_cell009.1, root088_m3_q2F_zneg_048_cell009.2, root088_m3_q2F_zneg_048_cell010.1, root088_m3_q2F_zneg_048_cell010.2, root088_m3_q2F_zneg_048_cell011.1, root088_m3_q2F_zneg_048_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
