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

/-- Breakpoints of cells 672..683 of piece `zneg` (q = 4). -/
def q4F_zneg_056_b : List QF := [
  (-2073, 1024), (-2587, 1280), (-10331, 5120), (-5157, 2560),
  (-10297, 5120), (-257, 128), (-10263, 5120), (-5123, 2560),
  (-10229, 5120), (-2553, 1280), (-2039, 1024), (-5089, 2560),
  (-10161, 5120)]

private theorem root088_m3_q4F_zneg_056_cell000 :
    qlt (-2073, 1024) (-2587, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2073, 1024) (-2587, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell001 :
    qlt (-2587, 1280) (-10331, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2587, 1280) (-10331, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell002 :
    qlt (-10331, 5120) (-5157, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10331, 5120) (-5157, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell003 :
    qlt (-5157, 2560) (-10297, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5157, 2560) (-10297, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell004 :
    qlt (-10297, 5120) (-257, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10297, 5120) (-257, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell005 :
    qlt (-257, 128) (-10263, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-257, 128) (-10263, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell006 :
    qlt (-10263, 5120) (-5123, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10263, 5120) (-5123, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell007 :
    qlt (-5123, 2560) (-10229, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5123, 2560) (-10229, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell008 :
    qlt (-10229, 5120) (-2553, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10229, 5120) (-2553, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell009 :
    qlt (-2553, 1280) (-2039, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2553, 1280) (-2039, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell010 :
    qlt (-2039, 1024) (-5089, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2039, 1024) (-5089, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_056_cell011 :
    qlt (-5089, 2560) (-10161, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5089, 2560) (-10161, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_056 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_056_b = true := by
  simp only [q4F_zneg_056_b, cellsOK, root088_m3_q4F_zneg_056_cell000.1, root088_m3_q4F_zneg_056_cell000.2, root088_m3_q4F_zneg_056_cell001.1, root088_m3_q4F_zneg_056_cell001.2, root088_m3_q4F_zneg_056_cell002.1, root088_m3_q4F_zneg_056_cell002.2, root088_m3_q4F_zneg_056_cell003.1, root088_m3_q4F_zneg_056_cell003.2, root088_m3_q4F_zneg_056_cell004.1, root088_m3_q4F_zneg_056_cell004.2, root088_m3_q4F_zneg_056_cell005.1, root088_m3_q4F_zneg_056_cell005.2, root088_m3_q4F_zneg_056_cell006.1, root088_m3_q4F_zneg_056_cell006.2, root088_m3_q4F_zneg_056_cell007.1, root088_m3_q4F_zneg_056_cell007.2, root088_m3_q4F_zneg_056_cell008.1, root088_m3_q4F_zneg_056_cell008.2, root088_m3_q4F_zneg_056_cell009.1, root088_m3_q4F_zneg_056_cell009.2, root088_m3_q4F_zneg_056_cell010.1, root088_m3_q4F_zneg_056_cell010.2, root088_m3_q4F_zneg_056_cell011.1, root088_m3_q4F_zneg_056_cell011.2, Bool.true_and]

/-- Breakpoints of cells 684..695 of piece `zneg` (q = 4). -/
def q4F_zneg_057_b : List QF := [
  (-10161, 5120), (-317, 160), (-10127, 5120), (-1011, 512),
  (-10093, 5120), (-2519, 1280), (-10059, 5120), (-5021, 2560),
  (-2005, 1024), (-1251, 640), (-9991, 5120), (-4987, 2560),
  (-9957, 5120)]

private theorem root088_m3_q4F_zneg_057_cell000 :
    qlt (-10161, 5120) (-317, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10161, 5120) (-317, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell001 :
    qlt (-317, 160) (-10127, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-317, 160) (-10127, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell002 :
    qlt (-10127, 5120) (-1011, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10127, 5120) (-1011, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell003 :
    qlt (-1011, 512) (-10093, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1011, 512) (-10093, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell004 :
    qlt (-10093, 5120) (-2519, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10093, 5120) (-2519, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell005 :
    qlt (-2519, 1280) (-10059, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2519, 1280) (-10059, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell006 :
    qlt (-10059, 5120) (-5021, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10059, 5120) (-5021, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell007 :
    qlt (-5021, 2560) (-2005, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5021, 2560) (-2005, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell008 :
    qlt (-2005, 1024) (-1251, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2005, 1024) (-1251, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell009 :
    qlt (-1251, 640) (-9991, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1251, 640) (-9991, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell010 :
    qlt (-9991, 5120) (-4987, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9991, 5120) (-4987, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_057_cell011 :
    qlt (-4987, 2560) (-9957, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4987, 2560) (-9957, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_057 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_057_b = true := by
  simp only [q4F_zneg_057_b, cellsOK, root088_m3_q4F_zneg_057_cell000.1, root088_m3_q4F_zneg_057_cell000.2, root088_m3_q4F_zneg_057_cell001.1, root088_m3_q4F_zneg_057_cell001.2, root088_m3_q4F_zneg_057_cell002.1, root088_m3_q4F_zneg_057_cell002.2, root088_m3_q4F_zneg_057_cell003.1, root088_m3_q4F_zneg_057_cell003.2, root088_m3_q4F_zneg_057_cell004.1, root088_m3_q4F_zneg_057_cell004.2, root088_m3_q4F_zneg_057_cell005.1, root088_m3_q4F_zneg_057_cell005.2, root088_m3_q4F_zneg_057_cell006.1, root088_m3_q4F_zneg_057_cell006.2, root088_m3_q4F_zneg_057_cell007.1, root088_m3_q4F_zneg_057_cell007.2, root088_m3_q4F_zneg_057_cell008.1, root088_m3_q4F_zneg_057_cell008.2, root088_m3_q4F_zneg_057_cell009.1, root088_m3_q4F_zneg_057_cell009.2, root088_m3_q4F_zneg_057_cell010.1, root088_m3_q4F_zneg_057_cell010.2, root088_m3_q4F_zneg_057_cell011.1, root088_m3_q4F_zneg_057_cell011.2, Bool.true_and]

/-- Breakpoints of cells 696..707 of piece `zneg` (q = 4). -/
def q4F_zneg_058_b : List QF := [
  (-9957, 5120), (-497, 256), (-9923, 5120), (-4953, 2560),
  (-9889, 5120), (-617, 320), (-1971, 1024), (-4919, 2560),
  (-9821, 5120), (-2451, 1280), (-9787, 5120), (-977, 512),
  (-9753, 5120)]

private theorem root088_m3_q4F_zneg_058_cell000 :
    qlt (-9957, 5120) (-497, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9957, 5120) (-497, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell001 :
    qlt (-497, 256) (-9923, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-497, 256) (-9923, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell002 :
    qlt (-9923, 5120) (-4953, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9923, 5120) (-4953, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell003 :
    qlt (-4953, 2560) (-9889, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4953, 2560) (-9889, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell004 :
    qlt (-9889, 5120) (-617, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9889, 5120) (-617, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell005 :
    qlt (-617, 320) (-1971, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-617, 320) (-1971, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell006 :
    qlt (-1971, 1024) (-4919, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1971, 1024) (-4919, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell007 :
    qlt (-4919, 2560) (-9821, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4919, 2560) (-9821, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell008 :
    qlt (-9821, 5120) (-2451, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9821, 5120) (-2451, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell009 :
    qlt (-2451, 1280) (-9787, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2451, 1280) (-9787, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell010 :
    qlt (-9787, 5120) (-977, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9787, 5120) (-977, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_058_cell011 :
    qlt (-977, 512) (-9753, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-977, 512) (-9753, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_058 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_058_b = true := by
  simp only [q4F_zneg_058_b, cellsOK, root088_m3_q4F_zneg_058_cell000.1, root088_m3_q4F_zneg_058_cell000.2, root088_m3_q4F_zneg_058_cell001.1, root088_m3_q4F_zneg_058_cell001.2, root088_m3_q4F_zneg_058_cell002.1, root088_m3_q4F_zneg_058_cell002.2, root088_m3_q4F_zneg_058_cell003.1, root088_m3_q4F_zneg_058_cell003.2, root088_m3_q4F_zneg_058_cell004.1, root088_m3_q4F_zneg_058_cell004.2, root088_m3_q4F_zneg_058_cell005.1, root088_m3_q4F_zneg_058_cell005.2, root088_m3_q4F_zneg_058_cell006.1, root088_m3_q4F_zneg_058_cell006.2, root088_m3_q4F_zneg_058_cell007.1, root088_m3_q4F_zneg_058_cell007.2, root088_m3_q4F_zneg_058_cell008.1, root088_m3_q4F_zneg_058_cell008.2, root088_m3_q4F_zneg_058_cell009.1, root088_m3_q4F_zneg_058_cell009.2, root088_m3_q4F_zneg_058_cell010.1, root088_m3_q4F_zneg_058_cell010.2, root088_m3_q4F_zneg_058_cell011.1, root088_m3_q4F_zneg_058_cell011.2, Bool.true_and]

/-- Breakpoints of cells 708..719 of piece `zneg` (q = 4). -/
def q4F_zneg_059_b : List QF := [
  (-9753, 5120), (-1217, 640), (-9719, 5120), (-4851, 2560),
  (-1937, 1024), (-2417, 1280), (-9651, 5120), (-4817, 2560),
  (-9617, 5120), (-15, 8), (-9583, 5120), (-4783, 2560),
  (-9549, 5120)]

private theorem root088_m3_q4F_zneg_059_cell000 :
    qlt (-9753, 5120) (-1217, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9753, 5120) (-1217, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell001 :
    qlt (-1217, 640) (-9719, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1217, 640) (-9719, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell002 :
    qlt (-9719, 5120) (-4851, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9719, 5120) (-4851, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell003 :
    qlt (-4851, 2560) (-1937, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4851, 2560) (-1937, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell004 :
    qlt (-1937, 1024) (-2417, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1937, 1024) (-2417, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell005 :
    qlt (-2417, 1280) (-9651, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2417, 1280) (-9651, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell006 :
    qlt (-9651, 5120) (-4817, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9651, 5120) (-4817, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell007 :
    qlt (-4817, 2560) (-9617, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4817, 2560) (-9617, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell008 :
    qlt (-9617, 5120) (-15, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9617, 5120) (-15, 8)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell009 :
    qlt (-15, 8) (-9583, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-15, 8) (-9583, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell010 :
    qlt (-9583, 5120) (-4783, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9583, 5120) (-4783, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_059_cell011 :
    qlt (-4783, 2560) (-9549, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4783, 2560) (-9549, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_059 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_059_b = true := by
  simp only [q4F_zneg_059_b, cellsOK, root088_m3_q4F_zneg_059_cell000.1, root088_m3_q4F_zneg_059_cell000.2, root088_m3_q4F_zneg_059_cell001.1, root088_m3_q4F_zneg_059_cell001.2, root088_m3_q4F_zneg_059_cell002.1, root088_m3_q4F_zneg_059_cell002.2, root088_m3_q4F_zneg_059_cell003.1, root088_m3_q4F_zneg_059_cell003.2, root088_m3_q4F_zneg_059_cell004.1, root088_m3_q4F_zneg_059_cell004.2, root088_m3_q4F_zneg_059_cell005.1, root088_m3_q4F_zneg_059_cell005.2, root088_m3_q4F_zneg_059_cell006.1, root088_m3_q4F_zneg_059_cell006.2, root088_m3_q4F_zneg_059_cell007.1, root088_m3_q4F_zneg_059_cell007.2, root088_m3_q4F_zneg_059_cell008.1, root088_m3_q4F_zneg_059_cell008.2, root088_m3_q4F_zneg_059_cell009.1, root088_m3_q4F_zneg_059_cell009.2, root088_m3_q4F_zneg_059_cell010.1, root088_m3_q4F_zneg_059_cell010.2, root088_m3_q4F_zneg_059_cell011.1, root088_m3_q4F_zneg_059_cell011.2, Bool.true_and]

/-- Breakpoints of cells 720..731 of piece `zneg` (q = 4). -/
def q4F_zneg_060_b : List QF := [
  (-9549, 5120), (-2383, 1280), (-1903, 1024), (-4749, 2560),
  (-9481, 5120), (-1183, 640), (-9447, 5120), (-943, 512),
  (-9413, 5120), (-2349, 1280), (-9379, 5120), (-4681, 2560),
  (-1869, 1024)]

private theorem root088_m3_q4F_zneg_060_cell000 :
    qlt (-9549, 5120) (-2383, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9549, 5120) (-2383, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell001 :
    qlt (-2383, 1280) (-1903, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2383, 1280) (-1903, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell002 :
    qlt (-1903, 1024) (-4749, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1903, 1024) (-4749, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell003 :
    qlt (-4749, 2560) (-9481, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4749, 2560) (-9481, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell004 :
    qlt (-9481, 5120) (-1183, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9481, 5120) (-1183, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell005 :
    qlt (-1183, 640) (-9447, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1183, 640) (-9447, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell006 :
    qlt (-9447, 5120) (-943, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9447, 5120) (-943, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell007 :
    qlt (-943, 512) (-9413, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-943, 512) (-9413, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell008 :
    qlt (-9413, 5120) (-2349, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9413, 5120) (-2349, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell009 :
    qlt (-2349, 1280) (-9379, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2349, 1280) (-9379, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell010 :
    qlt (-9379, 5120) (-4681, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9379, 5120) (-4681, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_060_cell011 :
    qlt (-4681, 2560) (-1869, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4681, 2560) (-1869, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_060 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_060_b = true := by
  simp only [q4F_zneg_060_b, cellsOK, root088_m3_q4F_zneg_060_cell000.1, root088_m3_q4F_zneg_060_cell000.2, root088_m3_q4F_zneg_060_cell001.1, root088_m3_q4F_zneg_060_cell001.2, root088_m3_q4F_zneg_060_cell002.1, root088_m3_q4F_zneg_060_cell002.2, root088_m3_q4F_zneg_060_cell003.1, root088_m3_q4F_zneg_060_cell003.2, root088_m3_q4F_zneg_060_cell004.1, root088_m3_q4F_zneg_060_cell004.2, root088_m3_q4F_zneg_060_cell005.1, root088_m3_q4F_zneg_060_cell005.2, root088_m3_q4F_zneg_060_cell006.1, root088_m3_q4F_zneg_060_cell006.2, root088_m3_q4F_zneg_060_cell007.1, root088_m3_q4F_zneg_060_cell007.2, root088_m3_q4F_zneg_060_cell008.1, root088_m3_q4F_zneg_060_cell008.2, root088_m3_q4F_zneg_060_cell009.1, root088_m3_q4F_zneg_060_cell009.2, root088_m3_q4F_zneg_060_cell010.1, root088_m3_q4F_zneg_060_cell010.2, root088_m3_q4F_zneg_060_cell011.1, root088_m3_q4F_zneg_060_cell011.2, Bool.true_and]

/-- Breakpoints of cells 732..743 of piece `zneg` (q = 4). -/
def q4F_zneg_061_b : List QF := [
  (-1869, 1024), (-583, 320), (-9311, 5120), (-4647, 2560),
  (-9277, 5120), (-463, 256), (-9243, 5120), (-4613, 2560),
  (-9209, 5120), (-1149, 640), (-1835, 1024), (-4579, 2560),
  (-9141, 5120)]

private theorem root088_m3_q4F_zneg_061_cell000 :
    qlt (-1869, 1024) (-583, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1869, 1024) (-583, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell001 :
    qlt (-583, 320) (-9311, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-583, 320) (-9311, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell002 :
    qlt (-9311, 5120) (-4647, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9311, 5120) (-4647, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell003 :
    qlt (-4647, 2560) (-9277, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4647, 2560) (-9277, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell004 :
    qlt (-9277, 5120) (-463, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9277, 5120) (-463, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell005 :
    qlt (-463, 256) (-9243, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-463, 256) (-9243, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell006 :
    qlt (-9243, 5120) (-4613, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9243, 5120) (-4613, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell007 :
    qlt (-4613, 2560) (-9209, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4613, 2560) (-9209, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell008 :
    qlt (-9209, 5120) (-1149, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9209, 5120) (-1149, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell009 :
    qlt (-1149, 640) (-1835, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1149, 640) (-1835, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell010 :
    qlt (-1835, 1024) (-4579, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1835, 1024) (-4579, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_061_cell011 :
    qlt (-4579, 2560) (-9141, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4579, 2560) (-9141, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_061 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_061_b = true := by
  simp only [q4F_zneg_061_b, cellsOK, root088_m3_q4F_zneg_061_cell000.1, root088_m3_q4F_zneg_061_cell000.2, root088_m3_q4F_zneg_061_cell001.1, root088_m3_q4F_zneg_061_cell001.2, root088_m3_q4F_zneg_061_cell002.1, root088_m3_q4F_zneg_061_cell002.2, root088_m3_q4F_zneg_061_cell003.1, root088_m3_q4F_zneg_061_cell003.2, root088_m3_q4F_zneg_061_cell004.1, root088_m3_q4F_zneg_061_cell004.2, root088_m3_q4F_zneg_061_cell005.1, root088_m3_q4F_zneg_061_cell005.2, root088_m3_q4F_zneg_061_cell006.1, root088_m3_q4F_zneg_061_cell006.2, root088_m3_q4F_zneg_061_cell007.1, root088_m3_q4F_zneg_061_cell007.2, root088_m3_q4F_zneg_061_cell008.1, root088_m3_q4F_zneg_061_cell008.2, root088_m3_q4F_zneg_061_cell009.1, root088_m3_q4F_zneg_061_cell009.2, root088_m3_q4F_zneg_061_cell010.1, root088_m3_q4F_zneg_061_cell010.2, root088_m3_q4F_zneg_061_cell011.1, root088_m3_q4F_zneg_061_cell011.2, Bool.true_and]

/-- Breakpoints of cells 744..755 of piece `zneg` (q = 4). -/
def q4F_zneg_062_b : List QF := [
  (-9141, 5120), (-2281, 1280), (-9107, 5120), (-909, 512),
  (-9073, 5120), (-283, 160), (-9039, 5120), (-4511, 2560),
  (-1801, 1024), (-2247, 1280), (-8971, 5120), (-4477, 2560),
  (-8937, 5120)]

private theorem root088_m3_q4F_zneg_062_cell000 :
    qlt (-9141, 5120) (-2281, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9141, 5120) (-2281, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell001 :
    qlt (-2281, 1280) (-9107, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2281, 1280) (-9107, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell002 :
    qlt (-9107, 5120) (-909, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9107, 5120) (-909, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell003 :
    qlt (-909, 512) (-9073, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-909, 512) (-9073, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell004 :
    qlt (-9073, 5120) (-283, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9073, 5120) (-283, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell005 :
    qlt (-283, 160) (-9039, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-283, 160) (-9039, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell006 :
    qlt (-9039, 5120) (-4511, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9039, 5120) (-4511, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell007 :
    qlt (-4511, 2560) (-1801, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4511, 2560) (-1801, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell008 :
    qlt (-1801, 1024) (-2247, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1801, 1024) (-2247, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell009 :
    qlt (-2247, 1280) (-8971, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2247, 1280) (-8971, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell010 :
    qlt (-8971, 5120) (-4477, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8971, 5120) (-4477, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_062_cell011 :
    qlt (-4477, 2560) (-8937, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4477, 2560) (-8937, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_062 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_062_b = true := by
  simp only [q4F_zneg_062_b, cellsOK, root088_m3_q4F_zneg_062_cell000.1, root088_m3_q4F_zneg_062_cell000.2, root088_m3_q4F_zneg_062_cell001.1, root088_m3_q4F_zneg_062_cell001.2, root088_m3_q4F_zneg_062_cell002.1, root088_m3_q4F_zneg_062_cell002.2, root088_m3_q4F_zneg_062_cell003.1, root088_m3_q4F_zneg_062_cell003.2, root088_m3_q4F_zneg_062_cell004.1, root088_m3_q4F_zneg_062_cell004.2, root088_m3_q4F_zneg_062_cell005.1, root088_m3_q4F_zneg_062_cell005.2, root088_m3_q4F_zneg_062_cell006.1, root088_m3_q4F_zneg_062_cell006.2, root088_m3_q4F_zneg_062_cell007.1, root088_m3_q4F_zneg_062_cell007.2, root088_m3_q4F_zneg_062_cell008.1, root088_m3_q4F_zneg_062_cell008.2, root088_m3_q4F_zneg_062_cell009.1, root088_m3_q4F_zneg_062_cell009.2, root088_m3_q4F_zneg_062_cell010.1, root088_m3_q4F_zneg_062_cell010.2, root088_m3_q4F_zneg_062_cell011.1, root088_m3_q4F_zneg_062_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
