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

/-- Breakpoints of cells 252..263 of piece `zneg` (q = 4). -/
def q4F_zneg_021_b : List QF := [
  (-3501, 1024), (-1093, 320), (-17471, 5120), (-8727, 2560),
  (-17437, 5120), (-871, 256), (-17403, 5120), (-8693, 2560),
  (-17369, 5120), (-2169, 640), (-3467, 1024), (-8659, 2560),
  (-17301, 5120)]

private theorem root088_m3_q4F_zneg_021_cell000 :
    qlt (-3501, 1024) (-1093, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3501, 1024) (-1093, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell001 :
    qlt (-1093, 320) (-17471, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1093, 320) (-17471, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell002 :
    qlt (-17471, 5120) (-8727, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17471, 5120) (-8727, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell003 :
    qlt (-8727, 2560) (-17437, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8727, 2560) (-17437, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell004 :
    qlt (-17437, 5120) (-871, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17437, 5120) (-871, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell005 :
    qlt (-871, 256) (-17403, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-871, 256) (-17403, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell006 :
    qlt (-17403, 5120) (-8693, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17403, 5120) (-8693, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell007 :
    qlt (-8693, 2560) (-17369, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8693, 2560) (-17369, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell008 :
    qlt (-17369, 5120) (-2169, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17369, 5120) (-2169, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell009 :
    qlt (-2169, 640) (-3467, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2169, 640) (-3467, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell010 :
    qlt (-3467, 1024) (-8659, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3467, 1024) (-8659, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_021_cell011 :
    qlt (-8659, 2560) (-17301, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8659, 2560) (-17301, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_021 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_021_b = true := by
  simp only [q4F_zneg_021_b, cellsOK, root088_m3_q4F_zneg_021_cell000.1, root088_m3_q4F_zneg_021_cell000.2, root088_m3_q4F_zneg_021_cell001.1, root088_m3_q4F_zneg_021_cell001.2, root088_m3_q4F_zneg_021_cell002.1, root088_m3_q4F_zneg_021_cell002.2, root088_m3_q4F_zneg_021_cell003.1, root088_m3_q4F_zneg_021_cell003.2, root088_m3_q4F_zneg_021_cell004.1, root088_m3_q4F_zneg_021_cell004.2, root088_m3_q4F_zneg_021_cell005.1, root088_m3_q4F_zneg_021_cell005.2, root088_m3_q4F_zneg_021_cell006.1, root088_m3_q4F_zneg_021_cell006.2, root088_m3_q4F_zneg_021_cell007.1, root088_m3_q4F_zneg_021_cell007.2, root088_m3_q4F_zneg_021_cell008.1, root088_m3_q4F_zneg_021_cell008.2, root088_m3_q4F_zneg_021_cell009.1, root088_m3_q4F_zneg_021_cell009.2, root088_m3_q4F_zneg_021_cell010.1, root088_m3_q4F_zneg_021_cell010.2, root088_m3_q4F_zneg_021_cell011.1, root088_m3_q4F_zneg_021_cell011.2, Bool.true_and]

/-- Breakpoints of cells 264..275 of piece `zneg` (q = 4). -/
def q4F_zneg_022_b : List QF := [
  (-17301, 5120), (-4321, 1280), (-17267, 5120), (-1725, 512),
  (-17233, 5120), (-269, 80), (-17199, 5120), (-8591, 2560),
  (-3433, 1024), (-4287, 1280), (-17131, 5120), (-8557, 2560),
  (-17097, 5120)]

private theorem root088_m3_q4F_zneg_022_cell000 :
    qlt (-17301, 5120) (-4321, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17301, 5120) (-4321, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell001 :
    qlt (-4321, 1280) (-17267, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4321, 1280) (-17267, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell002 :
    qlt (-17267, 5120) (-1725, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17267, 5120) (-1725, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell003 :
    qlt (-1725, 512) (-17233, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1725, 512) (-17233, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell004 :
    qlt (-17233, 5120) (-269, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17233, 5120) (-269, 80)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell005 :
    qlt (-269, 80) (-17199, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-269, 80) (-17199, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell006 :
    qlt (-17199, 5120) (-8591, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17199, 5120) (-8591, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell007 :
    qlt (-8591, 2560) (-3433, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8591, 2560) (-3433, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell008 :
    qlt (-3433, 1024) (-4287, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3433, 1024) (-4287, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell009 :
    qlt (-4287, 1280) (-17131, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4287, 1280) (-17131, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell010 :
    qlt (-17131, 5120) (-8557, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17131, 5120) (-8557, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_022_cell011 :
    qlt (-8557, 2560) (-17097, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8557, 2560) (-17097, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_022 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_022_b = true := by
  simp only [q4F_zneg_022_b, cellsOK, root088_m3_q4F_zneg_022_cell000.1, root088_m3_q4F_zneg_022_cell000.2, root088_m3_q4F_zneg_022_cell001.1, root088_m3_q4F_zneg_022_cell001.2, root088_m3_q4F_zneg_022_cell002.1, root088_m3_q4F_zneg_022_cell002.2, root088_m3_q4F_zneg_022_cell003.1, root088_m3_q4F_zneg_022_cell003.2, root088_m3_q4F_zneg_022_cell004.1, root088_m3_q4F_zneg_022_cell004.2, root088_m3_q4F_zneg_022_cell005.1, root088_m3_q4F_zneg_022_cell005.2, root088_m3_q4F_zneg_022_cell006.1, root088_m3_q4F_zneg_022_cell006.2, root088_m3_q4F_zneg_022_cell007.1, root088_m3_q4F_zneg_022_cell007.2, root088_m3_q4F_zneg_022_cell008.1, root088_m3_q4F_zneg_022_cell008.2, root088_m3_q4F_zneg_022_cell009.1, root088_m3_q4F_zneg_022_cell009.2, root088_m3_q4F_zneg_022_cell010.1, root088_m3_q4F_zneg_022_cell010.2, root088_m3_q4F_zneg_022_cell011.1, root088_m3_q4F_zneg_022_cell011.2, Bool.true_and]

/-- Breakpoints of cells 276..287 of piece `zneg` (q = 4). -/
def q4F_zneg_023_b : List QF := [
  (-17097, 5120), (-427, 128), (-17063, 5120), (-8523, 2560),
  (-17029, 5120), (-4253, 1280), (-3399, 1024), (-8489, 2560),
  (-16961, 5120), (-1059, 320), (-16927, 5120), (-1691, 512),
  (-16893, 5120)]

private theorem root088_m3_q4F_zneg_023_cell000 :
    qlt (-17097, 5120) (-427, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17097, 5120) (-427, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell001 :
    qlt (-427, 128) (-17063, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-427, 128) (-17063, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell002 :
    qlt (-17063, 5120) (-8523, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17063, 5120) (-8523, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell003 :
    qlt (-8523, 2560) (-17029, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8523, 2560) (-17029, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell004 :
    qlt (-17029, 5120) (-4253, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17029, 5120) (-4253, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell005 :
    qlt (-4253, 1280) (-3399, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4253, 1280) (-3399, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell006 :
    qlt (-3399, 1024) (-8489, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3399, 1024) (-8489, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell007 :
    qlt (-8489, 2560) (-16961, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8489, 2560) (-16961, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell008 :
    qlt (-16961, 5120) (-1059, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16961, 5120) (-1059, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell009 :
    qlt (-1059, 320) (-16927, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1059, 320) (-16927, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell010 :
    qlt (-16927, 5120) (-1691, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16927, 5120) (-1691, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_023_cell011 :
    qlt (-1691, 512) (-16893, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1691, 512) (-16893, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_023 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_023_b = true := by
  simp only [q4F_zneg_023_b, cellsOK, root088_m3_q4F_zneg_023_cell000.1, root088_m3_q4F_zneg_023_cell000.2, root088_m3_q4F_zneg_023_cell001.1, root088_m3_q4F_zneg_023_cell001.2, root088_m3_q4F_zneg_023_cell002.1, root088_m3_q4F_zneg_023_cell002.2, root088_m3_q4F_zneg_023_cell003.1, root088_m3_q4F_zneg_023_cell003.2, root088_m3_q4F_zneg_023_cell004.1, root088_m3_q4F_zneg_023_cell004.2, root088_m3_q4F_zneg_023_cell005.1, root088_m3_q4F_zneg_023_cell005.2, root088_m3_q4F_zneg_023_cell006.1, root088_m3_q4F_zneg_023_cell006.2, root088_m3_q4F_zneg_023_cell007.1, root088_m3_q4F_zneg_023_cell007.2, root088_m3_q4F_zneg_023_cell008.1, root088_m3_q4F_zneg_023_cell008.2, root088_m3_q4F_zneg_023_cell009.1, root088_m3_q4F_zneg_023_cell009.2, root088_m3_q4F_zneg_023_cell010.1, root088_m3_q4F_zneg_023_cell010.2, root088_m3_q4F_zneg_023_cell011.1, root088_m3_q4F_zneg_023_cell011.2, Bool.true_and]

/-- Breakpoints of cells 288..299 of piece `zneg` (q = 4). -/
def q4F_zneg_024_b : List QF := [
  (-16893, 5120), (-4219, 1280), (-16859, 5120), (-8421, 2560),
  (-3365, 1024), (-2101, 640), (-16791, 5120), (-8387, 2560),
  (-16757, 5120), (-837, 256), (-16723, 5120), (-8353, 2560),
  (-16689, 5120)]

private theorem root088_m3_q4F_zneg_024_cell000 :
    qlt (-16893, 5120) (-4219, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16893, 5120) (-4219, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell001 :
    qlt (-4219, 1280) (-16859, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4219, 1280) (-16859, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell002 :
    qlt (-16859, 5120) (-8421, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16859, 5120) (-8421, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell003 :
    qlt (-8421, 2560) (-3365, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8421, 2560) (-3365, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell004 :
    qlt (-3365, 1024) (-2101, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3365, 1024) (-2101, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell005 :
    qlt (-2101, 640) (-16791, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2101, 640) (-16791, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell006 :
    qlt (-16791, 5120) (-8387, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16791, 5120) (-8387, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell007 :
    qlt (-8387, 2560) (-16757, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8387, 2560) (-16757, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell008 :
    qlt (-16757, 5120) (-837, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16757, 5120) (-837, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell009 :
    qlt (-837, 256) (-16723, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-837, 256) (-16723, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell010 :
    qlt (-16723, 5120) (-8353, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16723, 5120) (-8353, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_024_cell011 :
    qlt (-8353, 2560) (-16689, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8353, 2560) (-16689, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_024 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_024_b = true := by
  simp only [q4F_zneg_024_b, cellsOK, root088_m3_q4F_zneg_024_cell000.1, root088_m3_q4F_zneg_024_cell000.2, root088_m3_q4F_zneg_024_cell001.1, root088_m3_q4F_zneg_024_cell001.2, root088_m3_q4F_zneg_024_cell002.1, root088_m3_q4F_zneg_024_cell002.2, root088_m3_q4F_zneg_024_cell003.1, root088_m3_q4F_zneg_024_cell003.2, root088_m3_q4F_zneg_024_cell004.1, root088_m3_q4F_zneg_024_cell004.2, root088_m3_q4F_zneg_024_cell005.1, root088_m3_q4F_zneg_024_cell005.2, root088_m3_q4F_zneg_024_cell006.1, root088_m3_q4F_zneg_024_cell006.2, root088_m3_q4F_zneg_024_cell007.1, root088_m3_q4F_zneg_024_cell007.2, root088_m3_q4F_zneg_024_cell008.1, root088_m3_q4F_zneg_024_cell008.2, root088_m3_q4F_zneg_024_cell009.1, root088_m3_q4F_zneg_024_cell009.2, root088_m3_q4F_zneg_024_cell010.1, root088_m3_q4F_zneg_024_cell010.2, root088_m3_q4F_zneg_024_cell011.1, root088_m3_q4F_zneg_024_cell011.2, Bool.true_and]

/-- Breakpoints of cells 300..311 of piece `zneg` (q = 4). -/
def q4F_zneg_025_b : List QF := [
  (-16689, 5120), (-521, 160), (-3331, 1024), (-8319, 2560),
  (-16621, 5120), (-4151, 1280), (-16587, 5120), (-1657, 512),
  (-16553, 5120), (-2067, 640), (-16519, 5120), (-8251, 2560),
  (-3297, 1024)]

private theorem root088_m3_q4F_zneg_025_cell000 :
    qlt (-16689, 5120) (-521, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16689, 5120) (-521, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell001 :
    qlt (-521, 160) (-3331, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-521, 160) (-3331, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell002 :
    qlt (-3331, 1024) (-8319, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3331, 1024) (-8319, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell003 :
    qlt (-8319, 2560) (-16621, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8319, 2560) (-16621, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell004 :
    qlt (-16621, 5120) (-4151, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16621, 5120) (-4151, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell005 :
    qlt (-4151, 1280) (-16587, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4151, 1280) (-16587, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell006 :
    qlt (-16587, 5120) (-1657, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16587, 5120) (-1657, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell007 :
    qlt (-1657, 512) (-16553, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1657, 512) (-16553, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell008 :
    qlt (-16553, 5120) (-2067, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16553, 5120) (-2067, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell009 :
    qlt (-2067, 640) (-16519, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2067, 640) (-16519, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell010 :
    qlt (-16519, 5120) (-8251, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16519, 5120) (-8251, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_025_cell011 :
    qlt (-8251, 2560) (-3297, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8251, 2560) (-3297, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_025 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_025_b = true := by
  simp only [q4F_zneg_025_b, cellsOK, root088_m3_q4F_zneg_025_cell000.1, root088_m3_q4F_zneg_025_cell000.2, root088_m3_q4F_zneg_025_cell001.1, root088_m3_q4F_zneg_025_cell001.2, root088_m3_q4F_zneg_025_cell002.1, root088_m3_q4F_zneg_025_cell002.2, root088_m3_q4F_zneg_025_cell003.1, root088_m3_q4F_zneg_025_cell003.2, root088_m3_q4F_zneg_025_cell004.1, root088_m3_q4F_zneg_025_cell004.2, root088_m3_q4F_zneg_025_cell005.1, root088_m3_q4F_zneg_025_cell005.2, root088_m3_q4F_zneg_025_cell006.1, root088_m3_q4F_zneg_025_cell006.2, root088_m3_q4F_zneg_025_cell007.1, root088_m3_q4F_zneg_025_cell007.2, root088_m3_q4F_zneg_025_cell008.1, root088_m3_q4F_zneg_025_cell008.2, root088_m3_q4F_zneg_025_cell009.1, root088_m3_q4F_zneg_025_cell009.2, root088_m3_q4F_zneg_025_cell010.1, root088_m3_q4F_zneg_025_cell010.2, root088_m3_q4F_zneg_025_cell011.1, root088_m3_q4F_zneg_025_cell011.2, Bool.true_and]

/-- Breakpoints of cells 312..323 of piece `zneg` (q = 4). -/
def q4F_zneg_026_b : List QF := [
  (-3297, 1024), (-4117, 1280), (-16451, 5120), (-8217, 2560),
  (-16417, 5120), (-205, 64), (-16383, 5120), (-8183, 2560),
  (-16349, 5120), (-4083, 1280), (-3263, 1024), (-8149, 2560),
  (-16281, 5120)]

private theorem root088_m3_q4F_zneg_026_cell000 :
    qlt (-3297, 1024) (-4117, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3297, 1024) (-4117, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell001 :
    qlt (-4117, 1280) (-16451, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4117, 1280) (-16451, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell002 :
    qlt (-16451, 5120) (-8217, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16451, 5120) (-8217, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell003 :
    qlt (-8217, 2560) (-16417, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8217, 2560) (-16417, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell004 :
    qlt (-16417, 5120) (-205, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16417, 5120) (-205, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell005 :
    qlt (-205, 64) (-16383, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-205, 64) (-16383, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell006 :
    qlt (-16383, 5120) (-8183, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16383, 5120) (-8183, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell007 :
    qlt (-8183, 2560) (-16349, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8183, 2560) (-16349, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell008 :
    qlt (-16349, 5120) (-4083, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16349, 5120) (-4083, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell009 :
    qlt (-4083, 1280) (-3263, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4083, 1280) (-3263, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell010 :
    qlt (-3263, 1024) (-8149, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3263, 1024) (-8149, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_026_cell011 :
    qlt (-8149, 2560) (-16281, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8149, 2560) (-16281, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_026 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_026_b = true := by
  simp only [q4F_zneg_026_b, cellsOK, root088_m3_q4F_zneg_026_cell000.1, root088_m3_q4F_zneg_026_cell000.2, root088_m3_q4F_zneg_026_cell001.1, root088_m3_q4F_zneg_026_cell001.2, root088_m3_q4F_zneg_026_cell002.1, root088_m3_q4F_zneg_026_cell002.2, root088_m3_q4F_zneg_026_cell003.1, root088_m3_q4F_zneg_026_cell003.2, root088_m3_q4F_zneg_026_cell004.1, root088_m3_q4F_zneg_026_cell004.2, root088_m3_q4F_zneg_026_cell005.1, root088_m3_q4F_zneg_026_cell005.2, root088_m3_q4F_zneg_026_cell006.1, root088_m3_q4F_zneg_026_cell006.2, root088_m3_q4F_zneg_026_cell007.1, root088_m3_q4F_zneg_026_cell007.2, root088_m3_q4F_zneg_026_cell008.1, root088_m3_q4F_zneg_026_cell008.2, root088_m3_q4F_zneg_026_cell009.1, root088_m3_q4F_zneg_026_cell009.2, root088_m3_q4F_zneg_026_cell010.1, root088_m3_q4F_zneg_026_cell010.2, root088_m3_q4F_zneg_026_cell011.1, root088_m3_q4F_zneg_026_cell011.2, Bool.true_and]

/-- Breakpoints of cells 324..335 of piece `zneg` (q = 4). -/
def q4F_zneg_027_b : List QF := [
  (-16281, 5120), (-2033, 640), (-16247, 5120), (-1623, 512),
  (-16213, 5120), (-4049, 1280), (-16179, 5120), (-8081, 2560),
  (-3229, 1024), (-63, 20), (-16111, 5120), (-8047, 2560),
  (-16077, 5120)]

private theorem root088_m3_q4F_zneg_027_cell000 :
    qlt (-16281, 5120) (-2033, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16281, 5120) (-2033, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell001 :
    qlt (-2033, 640) (-16247, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2033, 640) (-16247, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell002 :
    qlt (-16247, 5120) (-1623, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16247, 5120) (-1623, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell003 :
    qlt (-1623, 512) (-16213, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1623, 512) (-16213, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell004 :
    qlt (-16213, 5120) (-4049, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16213, 5120) (-4049, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell005 :
    qlt (-4049, 1280) (-16179, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4049, 1280) (-16179, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell006 :
    qlt (-16179, 5120) (-8081, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16179, 5120) (-8081, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell007 :
    qlt (-8081, 2560) (-3229, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8081, 2560) (-3229, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell008 :
    qlt (-3229, 1024) (-63, 20) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3229, 1024) (-63, 20)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell009 :
    qlt (-63, 20) (-16111, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-63, 20) (-16111, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell010 :
    qlt (-16111, 5120) (-8047, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16111, 5120) (-8047, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_027_cell011 :
    qlt (-8047, 2560) (-16077, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8047, 2560) (-16077, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_027 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_027_b = true := by
  simp only [q4F_zneg_027_b, cellsOK, root088_m3_q4F_zneg_027_cell000.1, root088_m3_q4F_zneg_027_cell000.2, root088_m3_q4F_zneg_027_cell001.1, root088_m3_q4F_zneg_027_cell001.2, root088_m3_q4F_zneg_027_cell002.1, root088_m3_q4F_zneg_027_cell002.2, root088_m3_q4F_zneg_027_cell003.1, root088_m3_q4F_zneg_027_cell003.2, root088_m3_q4F_zneg_027_cell004.1, root088_m3_q4F_zneg_027_cell004.2, root088_m3_q4F_zneg_027_cell005.1, root088_m3_q4F_zneg_027_cell005.2, root088_m3_q4F_zneg_027_cell006.1, root088_m3_q4F_zneg_027_cell006.2, root088_m3_q4F_zneg_027_cell007.1, root088_m3_q4F_zneg_027_cell007.2, root088_m3_q4F_zneg_027_cell008.1, root088_m3_q4F_zneg_027_cell008.2, root088_m3_q4F_zneg_027_cell009.1, root088_m3_q4F_zneg_027_cell009.2, root088_m3_q4F_zneg_027_cell010.1, root088_m3_q4F_zneg_027_cell010.2, root088_m3_q4F_zneg_027_cell011.1, root088_m3_q4F_zneg_027_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
