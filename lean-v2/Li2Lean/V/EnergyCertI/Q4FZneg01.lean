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

/-- Breakpoints of cells 84..95 of piece `zneg` (q = 4). -/
def q4F_zneg_007_b : List QF := [
  (-1997, 512), (-39923, 10240), (-19953, 5120), (-39889, 10240),
  (-623, 160), (-7971, 2048), (-19919, 5120), (-39821, 10240),
  (-9951, 2560), (-39787, 10240), (-3977, 1024), (-39753, 10240),
  (-4967, 1280)]

private theorem root088_m3_q4F_zneg_007_cell000 :
    qlt (-1997, 512) (-39923, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1997, 512) (-39923, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell001 :
    qlt (-39923, 10240) (-19953, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39923, 10240) (-19953, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell002 :
    qlt (-19953, 5120) (-39889, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19953, 5120) (-39889, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell003 :
    qlt (-39889, 10240) (-623, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39889, 10240) (-623, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell004 :
    qlt (-623, 160) (-7971, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-623, 160) (-7971, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell005 :
    qlt (-7971, 2048) (-19919, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7971, 2048) (-19919, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell006 :
    qlt (-19919, 5120) (-39821, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19919, 5120) (-39821, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell007 :
    qlt (-39821, 10240) (-9951, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39821, 10240) (-9951, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell008 :
    qlt (-9951, 2560) (-39787, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9951, 2560) (-39787, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell009 :
    qlt (-39787, 10240) (-3977, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39787, 10240) (-3977, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell010 :
    qlt (-3977, 1024) (-39753, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3977, 1024) (-39753, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_007_cell011 :
    qlt (-39753, 10240) (-4967, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39753, 10240) (-4967, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_007 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_007_b = true := by
  simp only [q4F_zneg_007_b, cellsOK, root088_m3_q4F_zneg_007_cell000.1, root088_m3_q4F_zneg_007_cell000.2, root088_m3_q4F_zneg_007_cell001.1, root088_m3_q4F_zneg_007_cell001.2, root088_m3_q4F_zneg_007_cell002.1, root088_m3_q4F_zneg_007_cell002.2, root088_m3_q4F_zneg_007_cell003.1, root088_m3_q4F_zneg_007_cell003.2, root088_m3_q4F_zneg_007_cell004.1, root088_m3_q4F_zneg_007_cell004.2, root088_m3_q4F_zneg_007_cell005.1, root088_m3_q4F_zneg_007_cell005.2, root088_m3_q4F_zneg_007_cell006.1, root088_m3_q4F_zneg_007_cell006.2, root088_m3_q4F_zneg_007_cell007.1, root088_m3_q4F_zneg_007_cell007.2, root088_m3_q4F_zneg_007_cell008.1, root088_m3_q4F_zneg_007_cell008.2, root088_m3_q4F_zneg_007_cell009.1, root088_m3_q4F_zneg_007_cell009.2, root088_m3_q4F_zneg_007_cell010.1, root088_m3_q4F_zneg_007_cell010.2, root088_m3_q4F_zneg_007_cell011.1, root088_m3_q4F_zneg_007_cell011.2, Bool.true_and]

/-- Breakpoints of cells 96..107 of piece `zneg` (q = 4). -/
def q4F_zneg_008_b : List QF := [
  (-4967, 1280), (-39719, 10240), (-19851, 5120), (-7937, 2048),
  (-9917, 2560), (-39651, 10240), (-19817, 5120), (-39617, 10240),
  (-495, 128), (-39583, 10240), (-19783, 5120), (-39549, 10240),
  (-9883, 2560)]

private theorem root088_m3_q4F_zneg_008_cell000 :
    qlt (-4967, 1280) (-39719, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4967, 1280) (-39719, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell001 :
    qlt (-39719, 10240) (-19851, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39719, 10240) (-19851, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell002 :
    qlt (-19851, 5120) (-7937, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19851, 5120) (-7937, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell003 :
    qlt (-7937, 2048) (-9917, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7937, 2048) (-9917, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell004 :
    qlt (-9917, 2560) (-39651, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9917, 2560) (-39651, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell005 :
    qlt (-39651, 10240) (-19817, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39651, 10240) (-19817, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell006 :
    qlt (-19817, 5120) (-39617, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19817, 5120) (-39617, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell007 :
    qlt (-39617, 10240) (-495, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39617, 10240) (-495, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell008 :
    qlt (-495, 128) (-39583, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-495, 128) (-39583, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell009 :
    qlt (-39583, 10240) (-19783, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39583, 10240) (-19783, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell010 :
    qlt (-19783, 5120) (-39549, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19783, 5120) (-39549, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_008_cell011 :
    qlt (-39549, 10240) (-9883, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39549, 10240) (-9883, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_008 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_008_b = true := by
  simp only [q4F_zneg_008_b, cellsOK, root088_m3_q4F_zneg_008_cell000.1, root088_m3_q4F_zneg_008_cell000.2, root088_m3_q4F_zneg_008_cell001.1, root088_m3_q4F_zneg_008_cell001.2, root088_m3_q4F_zneg_008_cell002.1, root088_m3_q4F_zneg_008_cell002.2, root088_m3_q4F_zneg_008_cell003.1, root088_m3_q4F_zneg_008_cell003.2, root088_m3_q4F_zneg_008_cell004.1, root088_m3_q4F_zneg_008_cell004.2, root088_m3_q4F_zneg_008_cell005.1, root088_m3_q4F_zneg_008_cell005.2, root088_m3_q4F_zneg_008_cell006.1, root088_m3_q4F_zneg_008_cell006.2, root088_m3_q4F_zneg_008_cell007.1, root088_m3_q4F_zneg_008_cell007.2, root088_m3_q4F_zneg_008_cell008.1, root088_m3_q4F_zneg_008_cell008.2, root088_m3_q4F_zneg_008_cell009.1, root088_m3_q4F_zneg_008_cell009.2, root088_m3_q4F_zneg_008_cell010.1, root088_m3_q4F_zneg_008_cell010.2, root088_m3_q4F_zneg_008_cell011.1, root088_m3_q4F_zneg_008_cell011.2, Bool.true_and]

/-- Breakpoints of cells 108..119 of piece `zneg` (q = 4). -/
def q4F_zneg_009_b : List QF := [
  (-9883, 2560), (-7903, 2048), (-19749, 5120), (-39481, 10240),
  (-4933, 1280), (-39447, 10240), (-3943, 1024), (-39413, 10240),
  (-9849, 2560), (-39379, 10240), (-19681, 5120), (-7869, 2048),
  (-1229, 320)]

private theorem root088_m3_q4F_zneg_009_cell000 :
    qlt (-9883, 2560) (-7903, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9883, 2560) (-7903, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell001 :
    qlt (-7903, 2048) (-19749, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7903, 2048) (-19749, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell002 :
    qlt (-19749, 5120) (-39481, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19749, 5120) (-39481, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell003 :
    qlt (-39481, 10240) (-4933, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39481, 10240) (-4933, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell004 :
    qlt (-4933, 1280) (-39447, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4933, 1280) (-39447, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell005 :
    qlt (-39447, 10240) (-3943, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39447, 10240) (-3943, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell006 :
    qlt (-3943, 1024) (-39413, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3943, 1024) (-39413, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell007 :
    qlt (-39413, 10240) (-9849, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39413, 10240) (-9849, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell008 :
    qlt (-9849, 2560) (-39379, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9849, 2560) (-39379, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell009 :
    qlt (-39379, 10240) (-19681, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39379, 10240) (-19681, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell010 :
    qlt (-19681, 5120) (-7869, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19681, 5120) (-7869, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_009_cell011 :
    qlt (-7869, 2048) (-1229, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7869, 2048) (-1229, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_009 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_009_b = true := by
  simp only [q4F_zneg_009_b, cellsOK, root088_m3_q4F_zneg_009_cell000.1, root088_m3_q4F_zneg_009_cell000.2, root088_m3_q4F_zneg_009_cell001.1, root088_m3_q4F_zneg_009_cell001.2, root088_m3_q4F_zneg_009_cell002.1, root088_m3_q4F_zneg_009_cell002.2, root088_m3_q4F_zneg_009_cell003.1, root088_m3_q4F_zneg_009_cell003.2, root088_m3_q4F_zneg_009_cell004.1, root088_m3_q4F_zneg_009_cell004.2, root088_m3_q4F_zneg_009_cell005.1, root088_m3_q4F_zneg_009_cell005.2, root088_m3_q4F_zneg_009_cell006.1, root088_m3_q4F_zneg_009_cell006.2, root088_m3_q4F_zneg_009_cell007.1, root088_m3_q4F_zneg_009_cell007.2, root088_m3_q4F_zneg_009_cell008.1, root088_m3_q4F_zneg_009_cell008.2, root088_m3_q4F_zneg_009_cell009.1, root088_m3_q4F_zneg_009_cell009.2, root088_m3_q4F_zneg_009_cell010.1, root088_m3_q4F_zneg_009_cell010.2, root088_m3_q4F_zneg_009_cell011.1, root088_m3_q4F_zneg_009_cell011.2, Bool.true_and]

/-- Breakpoints of cells 120..131 of piece `zneg` (q = 4). -/
def q4F_zneg_010_b : List QF := [
  (-1229, 320), (-39311, 10240), (-19647, 5120), (-1963, 512),
  (-19613, 5120), (-4899, 1280), (-19579, 5120), (-39141, 10240),
  (-9781, 2560), (-39107, 10240), (-3909, 1024), (-39073, 10240),
  (-2441, 640)]

private theorem root088_m3_q4F_zneg_010_cell000 :
    qlt (-1229, 320) (-39311, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1229, 320) (-39311, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell001 :
    qlt (-39311, 10240) (-19647, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39311, 10240) (-19647, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell002 :
    qlt (-19647, 5120) (-1963, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19647, 5120) (-1963, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell003 :
    qlt (-1963, 512) (-19613, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1963, 512) (-19613, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell004 :
    qlt (-19613, 5120) (-4899, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19613, 5120) (-4899, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell005 :
    qlt (-4899, 1280) (-19579, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4899, 1280) (-19579, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell006 :
    qlt (-19579, 5120) (-39141, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19579, 5120) (-39141, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell007 :
    qlt (-39141, 10240) (-9781, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39141, 10240) (-9781, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell008 :
    qlt (-9781, 2560) (-39107, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9781, 2560) (-39107, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell009 :
    qlt (-39107, 10240) (-3909, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39107, 10240) (-3909, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell010 :
    qlt (-3909, 1024) (-39073, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3909, 1024) (-39073, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_010_cell011 :
    qlt (-39073, 10240) (-2441, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39073, 10240) (-2441, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_010 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_010_b = true := by
  simp only [q4F_zneg_010_b, cellsOK, root088_m3_q4F_zneg_010_cell000.1, root088_m3_q4F_zneg_010_cell000.2, root088_m3_q4F_zneg_010_cell001.1, root088_m3_q4F_zneg_010_cell001.2, root088_m3_q4F_zneg_010_cell002.1, root088_m3_q4F_zneg_010_cell002.2, root088_m3_q4F_zneg_010_cell003.1, root088_m3_q4F_zneg_010_cell003.2, root088_m3_q4F_zneg_010_cell004.1, root088_m3_q4F_zneg_010_cell004.2, root088_m3_q4F_zneg_010_cell005.1, root088_m3_q4F_zneg_010_cell005.2, root088_m3_q4F_zneg_010_cell006.1, root088_m3_q4F_zneg_010_cell006.2, root088_m3_q4F_zneg_010_cell007.1, root088_m3_q4F_zneg_010_cell007.2, root088_m3_q4F_zneg_010_cell008.1, root088_m3_q4F_zneg_010_cell008.2, root088_m3_q4F_zneg_010_cell009.1, root088_m3_q4F_zneg_010_cell009.2, root088_m3_q4F_zneg_010_cell010.1, root088_m3_q4F_zneg_010_cell010.2, root088_m3_q4F_zneg_010_cell011.1, root088_m3_q4F_zneg_010_cell011.2, Bool.true_and]

/-- Breakpoints of cells 132..143 of piece `zneg` (q = 4). -/
def q4F_zneg_011_b : List QF := [
  (-2441, 640), (-39039, 10240), (-19511, 5120), (-9747, 2560),
  (-19477, 5120), (-973, 256), (-19443, 5120), (-9713, 2560),
  (-19409, 5120), (-303, 80), (-3875, 1024), (-9679, 2560),
  (-19341, 5120)]

private theorem root088_m3_q4F_zneg_011_cell000 :
    qlt (-2441, 640) (-39039, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2441, 640) (-39039, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell001 :
    qlt (-39039, 10240) (-19511, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39039, 10240) (-19511, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell002 :
    qlt (-19511, 5120) (-9747, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19511, 5120) (-9747, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell003 :
    qlt (-9747, 2560) (-19477, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9747, 2560) (-19477, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell004 :
    qlt (-19477, 5120) (-973, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19477, 5120) (-973, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell005 :
    qlt (-973, 256) (-19443, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-973, 256) (-19443, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell006 :
    qlt (-19443, 5120) (-9713, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19443, 5120) (-9713, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell007 :
    qlt (-9713, 2560) (-19409, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9713, 2560) (-19409, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell008 :
    qlt (-19409, 5120) (-303, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19409, 5120) (-303, 80)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell009 :
    qlt (-303, 80) (-3875, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-303, 80) (-3875, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell010 :
    qlt (-3875, 1024) (-9679, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3875, 1024) (-9679, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_011_cell011 :
    qlt (-9679, 2560) (-19341, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9679, 2560) (-19341, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_011 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_011_b = true := by
  simp only [q4F_zneg_011_b, cellsOK, root088_m3_q4F_zneg_011_cell000.1, root088_m3_q4F_zneg_011_cell000.2, root088_m3_q4F_zneg_011_cell001.1, root088_m3_q4F_zneg_011_cell001.2, root088_m3_q4F_zneg_011_cell002.1, root088_m3_q4F_zneg_011_cell002.2, root088_m3_q4F_zneg_011_cell003.1, root088_m3_q4F_zneg_011_cell003.2, root088_m3_q4F_zneg_011_cell004.1, root088_m3_q4F_zneg_011_cell004.2, root088_m3_q4F_zneg_011_cell005.1, root088_m3_q4F_zneg_011_cell005.2, root088_m3_q4F_zneg_011_cell006.1, root088_m3_q4F_zneg_011_cell006.2, root088_m3_q4F_zneg_011_cell007.1, root088_m3_q4F_zneg_011_cell007.2, root088_m3_q4F_zneg_011_cell008.1, root088_m3_q4F_zneg_011_cell008.2, root088_m3_q4F_zneg_011_cell009.1, root088_m3_q4F_zneg_011_cell009.2, root088_m3_q4F_zneg_011_cell010.1, root088_m3_q4F_zneg_011_cell010.2, root088_m3_q4F_zneg_011_cell011.1, root088_m3_q4F_zneg_011_cell011.2, Bool.true_and]

/-- Breakpoints of cells 144..155 of piece `zneg` (q = 4). -/
def q4F_zneg_012_b : List QF := [
  (-19341, 5120), (-4831, 1280), (-19307, 5120), (-1929, 512),
  (-19273, 5120), (-2407, 640), (-19239, 5120), (-9611, 2560),
  (-3841, 1024), (-4797, 1280), (-19171, 5120), (-9577, 2560),
  (-19137, 5120)]

private theorem root088_m3_q4F_zneg_012_cell000 :
    qlt (-19341, 5120) (-4831, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19341, 5120) (-4831, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell001 :
    qlt (-4831, 1280) (-19307, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4831, 1280) (-19307, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell002 :
    qlt (-19307, 5120) (-1929, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19307, 5120) (-1929, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell003 :
    qlt (-1929, 512) (-19273, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1929, 512) (-19273, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell004 :
    qlt (-19273, 5120) (-2407, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19273, 5120) (-2407, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell005 :
    qlt (-2407, 640) (-19239, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2407, 640) (-19239, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell006 :
    qlt (-19239, 5120) (-9611, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19239, 5120) (-9611, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell007 :
    qlt (-9611, 2560) (-3841, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9611, 2560) (-3841, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell008 :
    qlt (-3841, 1024) (-4797, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3841, 1024) (-4797, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell009 :
    qlt (-4797, 1280) (-19171, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4797, 1280) (-19171, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell010 :
    qlt (-19171, 5120) (-9577, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19171, 5120) (-9577, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_012_cell011 :
    qlt (-9577, 2560) (-19137, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9577, 2560) (-19137, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_012 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_012_b = true := by
  simp only [q4F_zneg_012_b, cellsOK, root088_m3_q4F_zneg_012_cell000.1, root088_m3_q4F_zneg_012_cell000.2, root088_m3_q4F_zneg_012_cell001.1, root088_m3_q4F_zneg_012_cell001.2, root088_m3_q4F_zneg_012_cell002.1, root088_m3_q4F_zneg_012_cell002.2, root088_m3_q4F_zneg_012_cell003.1, root088_m3_q4F_zneg_012_cell003.2, root088_m3_q4F_zneg_012_cell004.1, root088_m3_q4F_zneg_012_cell004.2, root088_m3_q4F_zneg_012_cell005.1, root088_m3_q4F_zneg_012_cell005.2, root088_m3_q4F_zneg_012_cell006.1, root088_m3_q4F_zneg_012_cell006.2, root088_m3_q4F_zneg_012_cell007.1, root088_m3_q4F_zneg_012_cell007.2, root088_m3_q4F_zneg_012_cell008.1, root088_m3_q4F_zneg_012_cell008.2, root088_m3_q4F_zneg_012_cell009.1, root088_m3_q4F_zneg_012_cell009.2, root088_m3_q4F_zneg_012_cell010.1, root088_m3_q4F_zneg_012_cell010.2, root088_m3_q4F_zneg_012_cell011.1, root088_m3_q4F_zneg_012_cell011.2, Bool.true_and]

/-- Breakpoints of cells 156..167 of piece `zneg` (q = 4). -/
def q4F_zneg_013_b : List QF := [
  (-19137, 5120), (-239, 64), (-19103, 5120), (-9543, 2560),
  (-19069, 5120), (-4763, 1280), (-3807, 1024), (-9509, 2560),
  (-19001, 5120), (-2373, 640), (-18967, 5120), (-1895, 512),
  (-18933, 5120)]

private theorem root088_m3_q4F_zneg_013_cell000 :
    qlt (-19137, 5120) (-239, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19137, 5120) (-239, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell001 :
    qlt (-239, 64) (-19103, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-239, 64) (-19103, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell002 :
    qlt (-19103, 5120) (-9543, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19103, 5120) (-9543, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell003 :
    qlt (-9543, 2560) (-19069, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9543, 2560) (-19069, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell004 :
    qlt (-19069, 5120) (-4763, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19069, 5120) (-4763, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell005 :
    qlt (-4763, 1280) (-3807, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4763, 1280) (-3807, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell006 :
    qlt (-3807, 1024) (-9509, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3807, 1024) (-9509, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell007 :
    qlt (-9509, 2560) (-19001, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9509, 2560) (-19001, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell008 :
    qlt (-19001, 5120) (-2373, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19001, 5120) (-2373, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell009 :
    qlt (-2373, 640) (-18967, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2373, 640) (-18967, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell010 :
    qlt (-18967, 5120) (-1895, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18967, 5120) (-1895, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_013_cell011 :
    qlt (-1895, 512) (-18933, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1895, 512) (-18933, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_013 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_013_b = true := by
  simp only [q4F_zneg_013_b, cellsOK, root088_m3_q4F_zneg_013_cell000.1, root088_m3_q4F_zneg_013_cell000.2, root088_m3_q4F_zneg_013_cell001.1, root088_m3_q4F_zneg_013_cell001.2, root088_m3_q4F_zneg_013_cell002.1, root088_m3_q4F_zneg_013_cell002.2, root088_m3_q4F_zneg_013_cell003.1, root088_m3_q4F_zneg_013_cell003.2, root088_m3_q4F_zneg_013_cell004.1, root088_m3_q4F_zneg_013_cell004.2, root088_m3_q4F_zneg_013_cell005.1, root088_m3_q4F_zneg_013_cell005.2, root088_m3_q4F_zneg_013_cell006.1, root088_m3_q4F_zneg_013_cell006.2, root088_m3_q4F_zneg_013_cell007.1, root088_m3_q4F_zneg_013_cell007.2, root088_m3_q4F_zneg_013_cell008.1, root088_m3_q4F_zneg_013_cell008.2, root088_m3_q4F_zneg_013_cell009.1, root088_m3_q4F_zneg_013_cell009.2, root088_m3_q4F_zneg_013_cell010.1, root088_m3_q4F_zneg_013_cell010.2, root088_m3_q4F_zneg_013_cell011.1, root088_m3_q4F_zneg_013_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
