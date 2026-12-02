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

/-- Breakpoints of cells 420..431 of piece `zneg` (q = 4). -/
def q4F_zneg_035_b : List QF := [
  (-14649, 5120), (-1829, 640), (-2923, 1024), (-7299, 2560),
  (-14581, 5120), (-3641, 1280), (-14547, 5120), (-1453, 512),
  (-14513, 5120), (-453, 160), (-14479, 5120), (-7231, 2560),
  (-2889, 1024)]

private theorem root088_m3_q4F_zneg_035_cell000 :
    qlt (-14649, 5120) (-1829, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14649, 5120) (-1829, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell001 :
    qlt (-1829, 640) (-2923, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1829, 640) (-2923, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell002 :
    qlt (-2923, 1024) (-7299, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2923, 1024) (-7299, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell003 :
    qlt (-7299, 2560) (-14581, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7299, 2560) (-14581, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell004 :
    qlt (-14581, 5120) (-3641, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14581, 5120) (-3641, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell005 :
    qlt (-3641, 1280) (-14547, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3641, 1280) (-14547, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell006 :
    qlt (-14547, 5120) (-1453, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14547, 5120) (-1453, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell007 :
    qlt (-1453, 512) (-14513, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1453, 512) (-14513, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell008 :
    qlt (-14513, 5120) (-453, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14513, 5120) (-453, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell009 :
    qlt (-453, 160) (-14479, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-453, 160) (-14479, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell010 :
    qlt (-14479, 5120) (-7231, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14479, 5120) (-7231, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_035_cell011 :
    qlt (-7231, 2560) (-2889, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7231, 2560) (-2889, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_035 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_035_b = true := by
  simp only [q4F_zneg_035_b, cellsOK, root088_m3_q4F_zneg_035_cell000.1, root088_m3_q4F_zneg_035_cell000.2, root088_m3_q4F_zneg_035_cell001.1, root088_m3_q4F_zneg_035_cell001.2, root088_m3_q4F_zneg_035_cell002.1, root088_m3_q4F_zneg_035_cell002.2, root088_m3_q4F_zneg_035_cell003.1, root088_m3_q4F_zneg_035_cell003.2, root088_m3_q4F_zneg_035_cell004.1, root088_m3_q4F_zneg_035_cell004.2, root088_m3_q4F_zneg_035_cell005.1, root088_m3_q4F_zneg_035_cell005.2, root088_m3_q4F_zneg_035_cell006.1, root088_m3_q4F_zneg_035_cell006.2, root088_m3_q4F_zneg_035_cell007.1, root088_m3_q4F_zneg_035_cell007.2, root088_m3_q4F_zneg_035_cell008.1, root088_m3_q4F_zneg_035_cell008.2, root088_m3_q4F_zneg_035_cell009.1, root088_m3_q4F_zneg_035_cell009.2, root088_m3_q4F_zneg_035_cell010.1, root088_m3_q4F_zneg_035_cell010.2, root088_m3_q4F_zneg_035_cell011.1, root088_m3_q4F_zneg_035_cell011.2, Bool.true_and]

/-- Breakpoints of cells 432..443 of piece `zneg` (q = 4). -/
def q4F_zneg_036_b : List QF := [
  (-2889, 1024), (-3607, 1280), (-14411, 5120), (-7197, 2560),
  (-14377, 5120), (-359, 128), (-14343, 5120), (-7163, 2560),
  (-14309, 5120), (-3573, 1280), (-2855, 1024), (-7129, 2560),
  (-14241, 5120)]

private theorem root088_m3_q4F_zneg_036_cell000 :
    qlt (-2889, 1024) (-3607, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2889, 1024) (-3607, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell001 :
    qlt (-3607, 1280) (-14411, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3607, 1280) (-14411, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell002 :
    qlt (-14411, 5120) (-7197, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14411, 5120) (-7197, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell003 :
    qlt (-7197, 2560) (-14377, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7197, 2560) (-14377, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell004 :
    qlt (-14377, 5120) (-359, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14377, 5120) (-359, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell005 :
    qlt (-359, 128) (-14343, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-359, 128) (-14343, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell006 :
    qlt (-14343, 5120) (-7163, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14343, 5120) (-7163, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell007 :
    qlt (-7163, 2560) (-14309, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7163, 2560) (-14309, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell008 :
    qlt (-14309, 5120) (-3573, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14309, 5120) (-3573, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell009 :
    qlt (-3573, 1280) (-2855, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3573, 1280) (-2855, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell010 :
    qlt (-2855, 1024) (-7129, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2855, 1024) (-7129, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_036_cell011 :
    qlt (-7129, 2560) (-14241, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7129, 2560) (-14241, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_036 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_036_b = true := by
  simp only [q4F_zneg_036_b, cellsOK, root088_m3_q4F_zneg_036_cell000.1, root088_m3_q4F_zneg_036_cell000.2, root088_m3_q4F_zneg_036_cell001.1, root088_m3_q4F_zneg_036_cell001.2, root088_m3_q4F_zneg_036_cell002.1, root088_m3_q4F_zneg_036_cell002.2, root088_m3_q4F_zneg_036_cell003.1, root088_m3_q4F_zneg_036_cell003.2, root088_m3_q4F_zneg_036_cell004.1, root088_m3_q4F_zneg_036_cell004.2, root088_m3_q4F_zneg_036_cell005.1, root088_m3_q4F_zneg_036_cell005.2, root088_m3_q4F_zneg_036_cell006.1, root088_m3_q4F_zneg_036_cell006.2, root088_m3_q4F_zneg_036_cell007.1, root088_m3_q4F_zneg_036_cell007.2, root088_m3_q4F_zneg_036_cell008.1, root088_m3_q4F_zneg_036_cell008.2, root088_m3_q4F_zneg_036_cell009.1, root088_m3_q4F_zneg_036_cell009.2, root088_m3_q4F_zneg_036_cell010.1, root088_m3_q4F_zneg_036_cell010.2, root088_m3_q4F_zneg_036_cell011.1, root088_m3_q4F_zneg_036_cell011.2, Bool.true_and]

/-- Breakpoints of cells 444..455 of piece `zneg` (q = 4). -/
def q4F_zneg_037_b : List QF := [
  (-14241, 5120), (-889, 320), (-14207, 5120), (-1419, 512),
  (-14173, 5120), (-3539, 1280), (-14139, 5120), (-7061, 2560),
  (-2821, 1024), (-1761, 640), (-14071, 5120), (-7027, 2560),
  (-14037, 5120)]

private theorem root088_m3_q4F_zneg_037_cell000 :
    qlt (-14241, 5120) (-889, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14241, 5120) (-889, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell001 :
    qlt (-889, 320) (-14207, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-889, 320) (-14207, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell002 :
    qlt (-14207, 5120) (-1419, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14207, 5120) (-1419, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell003 :
    qlt (-1419, 512) (-14173, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1419, 512) (-14173, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell004 :
    qlt (-14173, 5120) (-3539, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14173, 5120) (-3539, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell005 :
    qlt (-3539, 1280) (-14139, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3539, 1280) (-14139, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell006 :
    qlt (-14139, 5120) (-7061, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14139, 5120) (-7061, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell007 :
    qlt (-7061, 2560) (-2821, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7061, 2560) (-2821, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell008 :
    qlt (-2821, 1024) (-1761, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2821, 1024) (-1761, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell009 :
    qlt (-1761, 640) (-14071, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1761, 640) (-14071, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell010 :
    qlt (-14071, 5120) (-7027, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14071, 5120) (-7027, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_037_cell011 :
    qlt (-7027, 2560) (-14037, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7027, 2560) (-14037, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_037 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_037_b = true := by
  simp only [q4F_zneg_037_b, cellsOK, root088_m3_q4F_zneg_037_cell000.1, root088_m3_q4F_zneg_037_cell000.2, root088_m3_q4F_zneg_037_cell001.1, root088_m3_q4F_zneg_037_cell001.2, root088_m3_q4F_zneg_037_cell002.1, root088_m3_q4F_zneg_037_cell002.2, root088_m3_q4F_zneg_037_cell003.1, root088_m3_q4F_zneg_037_cell003.2, root088_m3_q4F_zneg_037_cell004.1, root088_m3_q4F_zneg_037_cell004.2, root088_m3_q4F_zneg_037_cell005.1, root088_m3_q4F_zneg_037_cell005.2, root088_m3_q4F_zneg_037_cell006.1, root088_m3_q4F_zneg_037_cell006.2, root088_m3_q4F_zneg_037_cell007.1, root088_m3_q4F_zneg_037_cell007.2, root088_m3_q4F_zneg_037_cell008.1, root088_m3_q4F_zneg_037_cell008.2, root088_m3_q4F_zneg_037_cell009.1, root088_m3_q4F_zneg_037_cell009.2, root088_m3_q4F_zneg_037_cell010.1, root088_m3_q4F_zneg_037_cell010.2, root088_m3_q4F_zneg_037_cell011.1, root088_m3_q4F_zneg_037_cell011.2, Bool.true_and]

/-- Breakpoints of cells 456..467 of piece `zneg` (q = 4). -/
def q4F_zneg_038_b : List QF := [
  (-14037, 5120), (-701, 256), (-14003, 5120), (-6993, 2560),
  (-13969, 5120), (-109, 40), (-2787, 1024), (-6959, 2560),
  (-13901, 5120), (-3471, 1280), (-13867, 5120), (-1385, 512),
  (-13833, 5120)]

private theorem root088_m3_q4F_zneg_038_cell000 :
    qlt (-14037, 5120) (-701, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14037, 5120) (-701, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell001 :
    qlt (-701, 256) (-14003, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-701, 256) (-14003, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell002 :
    qlt (-14003, 5120) (-6993, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-14003, 5120) (-6993, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell003 :
    qlt (-6993, 2560) (-13969, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6993, 2560) (-13969, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell004 :
    qlt (-13969, 5120) (-109, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13969, 5120) (-109, 40)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell005 :
    qlt (-109, 40) (-2787, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-109, 40) (-2787, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell006 :
    qlt (-2787, 1024) (-6959, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2787, 1024) (-6959, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell007 :
    qlt (-6959, 2560) (-13901, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6959, 2560) (-13901, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell008 :
    qlt (-13901, 5120) (-3471, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13901, 5120) (-3471, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell009 :
    qlt (-3471, 1280) (-13867, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3471, 1280) (-13867, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell010 :
    qlt (-13867, 5120) (-1385, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13867, 5120) (-1385, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_038_cell011 :
    qlt (-1385, 512) (-13833, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1385, 512) (-13833, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_038 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_038_b = true := by
  simp only [q4F_zneg_038_b, cellsOK, root088_m3_q4F_zneg_038_cell000.1, root088_m3_q4F_zneg_038_cell000.2, root088_m3_q4F_zneg_038_cell001.1, root088_m3_q4F_zneg_038_cell001.2, root088_m3_q4F_zneg_038_cell002.1, root088_m3_q4F_zneg_038_cell002.2, root088_m3_q4F_zneg_038_cell003.1, root088_m3_q4F_zneg_038_cell003.2, root088_m3_q4F_zneg_038_cell004.1, root088_m3_q4F_zneg_038_cell004.2, root088_m3_q4F_zneg_038_cell005.1, root088_m3_q4F_zneg_038_cell005.2, root088_m3_q4F_zneg_038_cell006.1, root088_m3_q4F_zneg_038_cell006.2, root088_m3_q4F_zneg_038_cell007.1, root088_m3_q4F_zneg_038_cell007.2, root088_m3_q4F_zneg_038_cell008.1, root088_m3_q4F_zneg_038_cell008.2, root088_m3_q4F_zneg_038_cell009.1, root088_m3_q4F_zneg_038_cell009.2, root088_m3_q4F_zneg_038_cell010.1, root088_m3_q4F_zneg_038_cell010.2, root088_m3_q4F_zneg_038_cell011.1, root088_m3_q4F_zneg_038_cell011.2, Bool.true_and]

/-- Breakpoints of cells 468..479 of piece `zneg` (q = 4). -/
def q4F_zneg_039_b : List QF := [
  (-13833, 5120), (-1727, 640), (-13799, 5120), (-6891, 2560),
  (-2753, 1024), (-3437, 1280), (-13731, 5120), (-6857, 2560),
  (-13697, 5120), (-171, 64), (-13663, 5120), (-6823, 2560),
  (-13629, 5120)]

private theorem root088_m3_q4F_zneg_039_cell000 :
    qlt (-13833, 5120) (-1727, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13833, 5120) (-1727, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell001 :
    qlt (-1727, 640) (-13799, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1727, 640) (-13799, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell002 :
    qlt (-13799, 5120) (-6891, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13799, 5120) (-6891, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell003 :
    qlt (-6891, 2560) (-2753, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6891, 2560) (-2753, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell004 :
    qlt (-2753, 1024) (-3437, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2753, 1024) (-3437, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell005 :
    qlt (-3437, 1280) (-13731, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3437, 1280) (-13731, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell006 :
    qlt (-13731, 5120) (-6857, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13731, 5120) (-6857, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell007 :
    qlt (-6857, 2560) (-13697, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6857, 2560) (-13697, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell008 :
    qlt (-13697, 5120) (-171, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13697, 5120) (-171, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell009 :
    qlt (-171, 64) (-13663, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-171, 64) (-13663, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell010 :
    qlt (-13663, 5120) (-6823, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13663, 5120) (-6823, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_039_cell011 :
    qlt (-6823, 2560) (-13629, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6823, 2560) (-13629, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_039 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_039_b = true := by
  simp only [q4F_zneg_039_b, cellsOK, root088_m3_q4F_zneg_039_cell000.1, root088_m3_q4F_zneg_039_cell000.2, root088_m3_q4F_zneg_039_cell001.1, root088_m3_q4F_zneg_039_cell001.2, root088_m3_q4F_zneg_039_cell002.1, root088_m3_q4F_zneg_039_cell002.2, root088_m3_q4F_zneg_039_cell003.1, root088_m3_q4F_zneg_039_cell003.2, root088_m3_q4F_zneg_039_cell004.1, root088_m3_q4F_zneg_039_cell004.2, root088_m3_q4F_zneg_039_cell005.1, root088_m3_q4F_zneg_039_cell005.2, root088_m3_q4F_zneg_039_cell006.1, root088_m3_q4F_zneg_039_cell006.2, root088_m3_q4F_zneg_039_cell007.1, root088_m3_q4F_zneg_039_cell007.2, root088_m3_q4F_zneg_039_cell008.1, root088_m3_q4F_zneg_039_cell008.2, root088_m3_q4F_zneg_039_cell009.1, root088_m3_q4F_zneg_039_cell009.2, root088_m3_q4F_zneg_039_cell010.1, root088_m3_q4F_zneg_039_cell010.2, root088_m3_q4F_zneg_039_cell011.1, root088_m3_q4F_zneg_039_cell011.2, Bool.true_and]

/-- Breakpoints of cells 480..491 of piece `zneg` (q = 4). -/
def q4F_zneg_040_b : List QF := [
  (-13629, 5120), (-3403, 1280), (-2719, 1024), (-6789, 2560),
  (-13561, 5120), (-1693, 640), (-13527, 5120), (-1351, 512),
  (-13493, 5120), (-3369, 1280), (-13459, 5120), (-6721, 2560),
  (-2685, 1024)]

private theorem root088_m3_q4F_zneg_040_cell000 :
    qlt (-13629, 5120) (-3403, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13629, 5120) (-3403, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell001 :
    qlt (-3403, 1280) (-2719, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3403, 1280) (-2719, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell002 :
    qlt (-2719, 1024) (-6789, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2719, 1024) (-6789, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell003 :
    qlt (-6789, 2560) (-13561, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6789, 2560) (-13561, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell004 :
    qlt (-13561, 5120) (-1693, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13561, 5120) (-1693, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell005 :
    qlt (-1693, 640) (-13527, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1693, 640) (-13527, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell006 :
    qlt (-13527, 5120) (-1351, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13527, 5120) (-1351, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell007 :
    qlt (-1351, 512) (-13493, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1351, 512) (-13493, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell008 :
    qlt (-13493, 5120) (-3369, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13493, 5120) (-3369, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell009 :
    qlt (-3369, 1280) (-13459, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3369, 1280) (-13459, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell010 :
    qlt (-13459, 5120) (-6721, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13459, 5120) (-6721, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_040_cell011 :
    qlt (-6721, 2560) (-2685, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6721, 2560) (-2685, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_040 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_040_b = true := by
  simp only [q4F_zneg_040_b, cellsOK, root088_m3_q4F_zneg_040_cell000.1, root088_m3_q4F_zneg_040_cell000.2, root088_m3_q4F_zneg_040_cell001.1, root088_m3_q4F_zneg_040_cell001.2, root088_m3_q4F_zneg_040_cell002.1, root088_m3_q4F_zneg_040_cell002.2, root088_m3_q4F_zneg_040_cell003.1, root088_m3_q4F_zneg_040_cell003.2, root088_m3_q4F_zneg_040_cell004.1, root088_m3_q4F_zneg_040_cell004.2, root088_m3_q4F_zneg_040_cell005.1, root088_m3_q4F_zneg_040_cell005.2, root088_m3_q4F_zneg_040_cell006.1, root088_m3_q4F_zneg_040_cell006.2, root088_m3_q4F_zneg_040_cell007.1, root088_m3_q4F_zneg_040_cell007.2, root088_m3_q4F_zneg_040_cell008.1, root088_m3_q4F_zneg_040_cell008.2, root088_m3_q4F_zneg_040_cell009.1, root088_m3_q4F_zneg_040_cell009.2, root088_m3_q4F_zneg_040_cell010.1, root088_m3_q4F_zneg_040_cell010.2, root088_m3_q4F_zneg_040_cell011.1, root088_m3_q4F_zneg_040_cell011.2, Bool.true_and]

/-- Breakpoints of cells 492..503 of piece `zneg` (q = 4). -/
def q4F_zneg_041_b : List QF := [
  (-2685, 1024), (-419, 160), (-13391, 5120), (-6687, 2560),
  (-13357, 5120), (-667, 256), (-13323, 5120), (-6653, 2560),
  (-13289, 5120), (-1659, 640), (-2651, 1024), (-6619, 2560),
  (-13221, 5120)]

private theorem root088_m3_q4F_zneg_041_cell000 :
    qlt (-2685, 1024) (-419, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2685, 1024) (-419, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell001 :
    qlt (-419, 160) (-13391, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-419, 160) (-13391, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell002 :
    qlt (-13391, 5120) (-6687, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13391, 5120) (-6687, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell003 :
    qlt (-6687, 2560) (-13357, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6687, 2560) (-13357, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell004 :
    qlt (-13357, 5120) (-667, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13357, 5120) (-667, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell005 :
    qlt (-667, 256) (-13323, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-667, 256) (-13323, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell006 :
    qlt (-13323, 5120) (-6653, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13323, 5120) (-6653, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell007 :
    qlt (-6653, 2560) (-13289, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6653, 2560) (-13289, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell008 :
    qlt (-13289, 5120) (-1659, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13289, 5120) (-1659, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell009 :
    qlt (-1659, 640) (-2651, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1659, 640) (-2651, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell010 :
    qlt (-2651, 1024) (-6619, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2651, 1024) (-6619, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_041_cell011 :
    qlt (-6619, 2560) (-13221, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6619, 2560) (-13221, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_041 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_041_b = true := by
  simp only [q4F_zneg_041_b, cellsOK, root088_m3_q4F_zneg_041_cell000.1, root088_m3_q4F_zneg_041_cell000.2, root088_m3_q4F_zneg_041_cell001.1, root088_m3_q4F_zneg_041_cell001.2, root088_m3_q4F_zneg_041_cell002.1, root088_m3_q4F_zneg_041_cell002.2, root088_m3_q4F_zneg_041_cell003.1, root088_m3_q4F_zneg_041_cell003.2, root088_m3_q4F_zneg_041_cell004.1, root088_m3_q4F_zneg_041_cell004.2, root088_m3_q4F_zneg_041_cell005.1, root088_m3_q4F_zneg_041_cell005.2, root088_m3_q4F_zneg_041_cell006.1, root088_m3_q4F_zneg_041_cell006.2, root088_m3_q4F_zneg_041_cell007.1, root088_m3_q4F_zneg_041_cell007.2, root088_m3_q4F_zneg_041_cell008.1, root088_m3_q4F_zneg_041_cell008.2, root088_m3_q4F_zneg_041_cell009.1, root088_m3_q4F_zneg_041_cell009.2, root088_m3_q4F_zneg_041_cell010.1, root088_m3_q4F_zneg_041_cell010.2, root088_m3_q4F_zneg_041_cell011.1, root088_m3_q4F_zneg_041_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
