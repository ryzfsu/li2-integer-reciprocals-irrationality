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

/-- Breakpoints of cells 252..263 of piece `zneg` (q = 2). -/
def q2F_zneg_021_b : List QF := [
  (-2077, 1280), (-4147, 2560), (-207, 128), (-4133, 2560),
  (-2063, 1280), (-4119, 2560), (-257, 160), (-821, 512),
  (-2049, 1280), (-4091, 2560), (-1021, 640), (-4077, 2560),
  (-407, 256)]

private theorem root088_m3_q2F_zneg_021_cell000 :
    qlt (-2077, 1280) (-4147, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2077, 1280) (-4147, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell001 :
    qlt (-4147, 2560) (-207, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4147, 2560) (-207, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell002 :
    qlt (-207, 128) (-4133, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-207, 128) (-4133, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell003 :
    qlt (-4133, 2560) (-2063, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4133, 2560) (-2063, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell004 :
    qlt (-2063, 1280) (-4119, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2063, 1280) (-4119, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell005 :
    qlt (-4119, 2560) (-257, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4119, 2560) (-257, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell006 :
    qlt (-257, 160) (-821, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-257, 160) (-821, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell007 :
    qlt (-821, 512) (-2049, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-821, 512) (-2049, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell008 :
    qlt (-2049, 1280) (-4091, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2049, 1280) (-4091, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell009 :
    qlt (-4091, 2560) (-1021, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4091, 2560) (-1021, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell010 :
    qlt (-1021, 640) (-4077, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1021, 640) (-4077, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_021_cell011 :
    qlt (-4077, 2560) (-407, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4077, 2560) (-407, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_021 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_021_b = true := by
  simp only [q2F_zneg_021_b, cellsOK, root088_m3_q2F_zneg_021_cell000.1, root088_m3_q2F_zneg_021_cell000.2, root088_m3_q2F_zneg_021_cell001.1, root088_m3_q2F_zneg_021_cell001.2, root088_m3_q2F_zneg_021_cell002.1, root088_m3_q2F_zneg_021_cell002.2, root088_m3_q2F_zneg_021_cell003.1, root088_m3_q2F_zneg_021_cell003.2, root088_m3_q2F_zneg_021_cell004.1, root088_m3_q2F_zneg_021_cell004.2, root088_m3_q2F_zneg_021_cell005.1, root088_m3_q2F_zneg_021_cell005.2, root088_m3_q2F_zneg_021_cell006.1, root088_m3_q2F_zneg_021_cell006.2, root088_m3_q2F_zneg_021_cell007.1, root088_m3_q2F_zneg_021_cell007.2, root088_m3_q2F_zneg_021_cell008.1, root088_m3_q2F_zneg_021_cell008.2, root088_m3_q2F_zneg_021_cell009.1, root088_m3_q2F_zneg_021_cell009.2, root088_m3_q2F_zneg_021_cell010.1, root088_m3_q2F_zneg_021_cell010.2, root088_m3_q2F_zneg_021_cell011.1, root088_m3_q2F_zneg_021_cell011.2, Bool.true_and]

/-- Breakpoints of cells 264..275 of piece `zneg` (q = 2). -/
def q2F_zneg_022_b : List QF := [
  (-407, 256), (-4063, 2560), (-507, 320), (-4049, 2560),
  (-2021, 1280), (-807, 512), (-1007, 640), (-4021, 2560),
  (-2007, 1280), (-4007, 2560), (-25, 16), (-3993, 2560),
  (-1993, 1280)]

private theorem root088_m3_q2F_zneg_022_cell000 :
    qlt (-407, 256) (-4063, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-407, 256) (-4063, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell001 :
    qlt (-4063, 2560) (-507, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4063, 2560) (-507, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell002 :
    qlt (-507, 320) (-4049, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-507, 320) (-4049, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell003 :
    qlt (-4049, 2560) (-2021, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4049, 2560) (-2021, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell004 :
    qlt (-2021, 1280) (-807, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2021, 1280) (-807, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell005 :
    qlt (-807, 512) (-1007, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-807, 512) (-1007, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell006 :
    qlt (-1007, 640) (-4021, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1007, 640) (-4021, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell007 :
    qlt (-4021, 2560) (-2007, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4021, 2560) (-2007, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell008 :
    qlt (-2007, 1280) (-4007, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2007, 1280) (-4007, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell009 :
    qlt (-4007, 2560) (-25, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4007, 2560) (-25, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell010 :
    qlt (-25, 16) (-3993, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-25, 16) (-3993, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_022_cell011 :
    qlt (-3993, 2560) (-1993, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3993, 2560) (-1993, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_022 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_022_b = true := by
  simp only [q2F_zneg_022_b, cellsOK, root088_m3_q2F_zneg_022_cell000.1, root088_m3_q2F_zneg_022_cell000.2, root088_m3_q2F_zneg_022_cell001.1, root088_m3_q2F_zneg_022_cell001.2, root088_m3_q2F_zneg_022_cell002.1, root088_m3_q2F_zneg_022_cell002.2, root088_m3_q2F_zneg_022_cell003.1, root088_m3_q2F_zneg_022_cell003.2, root088_m3_q2F_zneg_022_cell004.1, root088_m3_q2F_zneg_022_cell004.2, root088_m3_q2F_zneg_022_cell005.1, root088_m3_q2F_zneg_022_cell005.2, root088_m3_q2F_zneg_022_cell006.1, root088_m3_q2F_zneg_022_cell006.2, root088_m3_q2F_zneg_022_cell007.1, root088_m3_q2F_zneg_022_cell007.2, root088_m3_q2F_zneg_022_cell008.1, root088_m3_q2F_zneg_022_cell008.2, root088_m3_q2F_zneg_022_cell009.1, root088_m3_q2F_zneg_022_cell009.2, root088_m3_q2F_zneg_022_cell010.1, root088_m3_q2F_zneg_022_cell010.2, root088_m3_q2F_zneg_022_cell011.1, root088_m3_q2F_zneg_022_cell011.2, Bool.true_and]

/-- Breakpoints of cells 276..287 of piece `zneg` (q = 2). -/
def q2F_zneg_023_b : List QF := [
  (-1993, 1280), (-3979, 2560), (-993, 640), (-793, 512),
  (-1979, 1280), (-3951, 2560), (-493, 320), (-3937, 2560),
  (-393, 256), (-3923, 2560), (-979, 640), (-3909, 2560),
  (-1951, 1280)]

private theorem root088_m3_q2F_zneg_023_cell000 :
    qlt (-1993, 1280) (-3979, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1993, 1280) (-3979, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell001 :
    qlt (-3979, 2560) (-993, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3979, 2560) (-993, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell002 :
    qlt (-993, 640) (-793, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-993, 640) (-793, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell003 :
    qlt (-793, 512) (-1979, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-793, 512) (-1979, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell004 :
    qlt (-1979, 1280) (-3951, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1979, 1280) (-3951, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell005 :
    qlt (-3951, 2560) (-493, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3951, 2560) (-493, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell006 :
    qlt (-493, 320) (-3937, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-493, 320) (-3937, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell007 :
    qlt (-3937, 2560) (-393, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3937, 2560) (-393, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell008 :
    qlt (-393, 256) (-3923, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-393, 256) (-3923, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell009 :
    qlt (-3923, 2560) (-979, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3923, 2560) (-979, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell010 :
    qlt (-979, 640) (-3909, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-979, 640) (-3909, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_023_cell011 :
    qlt (-3909, 2560) (-1951, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3909, 2560) (-1951, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_023 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_023_b = true := by
  simp only [q2F_zneg_023_b, cellsOK, root088_m3_q2F_zneg_023_cell000.1, root088_m3_q2F_zneg_023_cell000.2, root088_m3_q2F_zneg_023_cell001.1, root088_m3_q2F_zneg_023_cell001.2, root088_m3_q2F_zneg_023_cell002.1, root088_m3_q2F_zneg_023_cell002.2, root088_m3_q2F_zneg_023_cell003.1, root088_m3_q2F_zneg_023_cell003.2, root088_m3_q2F_zneg_023_cell004.1, root088_m3_q2F_zneg_023_cell004.2, root088_m3_q2F_zneg_023_cell005.1, root088_m3_q2F_zneg_023_cell005.2, root088_m3_q2F_zneg_023_cell006.1, root088_m3_q2F_zneg_023_cell006.2, root088_m3_q2F_zneg_023_cell007.1, root088_m3_q2F_zneg_023_cell007.2, root088_m3_q2F_zneg_023_cell008.1, root088_m3_q2F_zneg_023_cell008.2, root088_m3_q2F_zneg_023_cell009.1, root088_m3_q2F_zneg_023_cell009.2, root088_m3_q2F_zneg_023_cell010.1, root088_m3_q2F_zneg_023_cell010.2, root088_m3_q2F_zneg_023_cell011.1, root088_m3_q2F_zneg_023_cell011.2, Bool.true_and]

/-- Breakpoints of cells 288..299 of piece `zneg` (q = 2). -/
def q2F_zneg_024_b : List QF := [
  (-1951, 1280), (-779, 512), (-243, 160), (-3881, 2560),
  (-1937, 1280), (-3867, 2560), (-193, 128), (-3853, 2560),
  (-1923, 1280), (-3839, 2560), (-479, 320), (-765, 512),
  (-1909, 1280)]

private theorem root088_m3_q2F_zneg_024_cell000 :
    qlt (-1951, 1280) (-779, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1951, 1280) (-779, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell001 :
    qlt (-779, 512) (-243, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-779, 512) (-243, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell002 :
    qlt (-243, 160) (-3881, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-243, 160) (-3881, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell003 :
    qlt (-3881, 2560) (-1937, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3881, 2560) (-1937, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell004 :
    qlt (-1937, 1280) (-3867, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1937, 1280) (-3867, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell005 :
    qlt (-3867, 2560) (-193, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3867, 2560) (-193, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell006 :
    qlt (-193, 128) (-3853, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-193, 128) (-3853, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell007 :
    qlt (-3853, 2560) (-1923, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3853, 2560) (-1923, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell008 :
    qlt (-1923, 1280) (-3839, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1923, 1280) (-3839, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell009 :
    qlt (-3839, 2560) (-479, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3839, 2560) (-479, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell010 :
    qlt (-479, 320) (-765, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-479, 320) (-765, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_024_cell011 :
    qlt (-765, 512) (-1909, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-765, 512) (-1909, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_024 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_024_b = true := by
  simp only [q2F_zneg_024_b, cellsOK, root088_m3_q2F_zneg_024_cell000.1, root088_m3_q2F_zneg_024_cell000.2, root088_m3_q2F_zneg_024_cell001.1, root088_m3_q2F_zneg_024_cell001.2, root088_m3_q2F_zneg_024_cell002.1, root088_m3_q2F_zneg_024_cell002.2, root088_m3_q2F_zneg_024_cell003.1, root088_m3_q2F_zneg_024_cell003.2, root088_m3_q2F_zneg_024_cell004.1, root088_m3_q2F_zneg_024_cell004.2, root088_m3_q2F_zneg_024_cell005.1, root088_m3_q2F_zneg_024_cell005.2, root088_m3_q2F_zneg_024_cell006.1, root088_m3_q2F_zneg_024_cell006.2, root088_m3_q2F_zneg_024_cell007.1, root088_m3_q2F_zneg_024_cell007.2, root088_m3_q2F_zneg_024_cell008.1, root088_m3_q2F_zneg_024_cell008.2, root088_m3_q2F_zneg_024_cell009.1, root088_m3_q2F_zneg_024_cell009.2, root088_m3_q2F_zneg_024_cell010.1, root088_m3_q2F_zneg_024_cell010.2, root088_m3_q2F_zneg_024_cell011.1, root088_m3_q2F_zneg_024_cell011.2, Bool.true_and]

/-- Breakpoints of cells 300..311 of piece `zneg` (q = 2). -/
def q2F_zneg_025_b : List QF := [
  (-1909, 1280), (-3811, 2560), (-951, 640), (-3797, 2560),
  (-379, 256), (-3783, 2560), (-59, 40), (-3769, 2560),
  (-1881, 1280), (-751, 512), (-937, 640), (-3741, 2560),
  (-1867, 1280)]

private theorem root088_m3_q2F_zneg_025_cell000 :
    qlt (-1909, 1280) (-3811, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1909, 1280) (-3811, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell001 :
    qlt (-3811, 2560) (-951, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3811, 2560) (-951, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell002 :
    qlt (-951, 640) (-3797, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-951, 640) (-3797, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell003 :
    qlt (-3797, 2560) (-379, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3797, 2560) (-379, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell004 :
    qlt (-379, 256) (-3783, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-379, 256) (-3783, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell005 :
    qlt (-3783, 2560) (-59, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3783, 2560) (-59, 40)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell006 :
    qlt (-59, 40) (-3769, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-59, 40) (-3769, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell007 :
    qlt (-3769, 2560) (-1881, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3769, 2560) (-1881, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell008 :
    qlt (-1881, 1280) (-751, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1881, 1280) (-751, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell009 :
    qlt (-751, 512) (-937, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-751, 512) (-937, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell010 :
    qlt (-937, 640) (-3741, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-937, 640) (-3741, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_025_cell011 :
    qlt (-3741, 2560) (-1867, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3741, 2560) (-1867, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_025 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_025_b = true := by
  simp only [q2F_zneg_025_b, cellsOK, root088_m3_q2F_zneg_025_cell000.1, root088_m3_q2F_zneg_025_cell000.2, root088_m3_q2F_zneg_025_cell001.1, root088_m3_q2F_zneg_025_cell001.2, root088_m3_q2F_zneg_025_cell002.1, root088_m3_q2F_zneg_025_cell002.2, root088_m3_q2F_zneg_025_cell003.1, root088_m3_q2F_zneg_025_cell003.2, root088_m3_q2F_zneg_025_cell004.1, root088_m3_q2F_zneg_025_cell004.2, root088_m3_q2F_zneg_025_cell005.1, root088_m3_q2F_zneg_025_cell005.2, root088_m3_q2F_zneg_025_cell006.1, root088_m3_q2F_zneg_025_cell006.2, root088_m3_q2F_zneg_025_cell007.1, root088_m3_q2F_zneg_025_cell007.2, root088_m3_q2F_zneg_025_cell008.1, root088_m3_q2F_zneg_025_cell008.2, root088_m3_q2F_zneg_025_cell009.1, root088_m3_q2F_zneg_025_cell009.2, root088_m3_q2F_zneg_025_cell010.1, root088_m3_q2F_zneg_025_cell010.2, root088_m3_q2F_zneg_025_cell011.1, root088_m3_q2F_zneg_025_cell011.2, Bool.true_and]

/-- Breakpoints of cells 312..323 of piece `zneg` (q = 2). -/
def q2F_zneg_026_b : List QF := [
  (-1867, 1280), (-3727, 2560), (-93, 64), (-3713, 2560),
  (-1853, 1280), (-3699, 2560), (-923, 640), (-737, 512),
  (-1839, 1280), (-3671, 2560), (-229, 160), (-3657, 2560),
  (-365, 256)]

private theorem root088_m3_q2F_zneg_026_cell000 :
    qlt (-1867, 1280) (-3727, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1867, 1280) (-3727, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell001 :
    qlt (-3727, 2560) (-93, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3727, 2560) (-93, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell002 :
    qlt (-93, 64) (-3713, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-93, 64) (-3713, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell003 :
    qlt (-3713, 2560) (-1853, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3713, 2560) (-1853, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell004 :
    qlt (-1853, 1280) (-3699, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1853, 1280) (-3699, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell005 :
    qlt (-3699, 2560) (-923, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3699, 2560) (-923, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell006 :
    qlt (-923, 640) (-737, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-923, 640) (-737, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell007 :
    qlt (-737, 512) (-1839, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-737, 512) (-1839, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell008 :
    qlt (-1839, 1280) (-3671, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1839, 1280) (-3671, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell009 :
    qlt (-3671, 2560) (-229, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3671, 2560) (-229, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell010 :
    qlt (-229, 160) (-3657, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-229, 160) (-3657, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_026_cell011 :
    qlt (-3657, 2560) (-365, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3657, 2560) (-365, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_026 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_026_b = true := by
  simp only [q2F_zneg_026_b, cellsOK, root088_m3_q2F_zneg_026_cell000.1, root088_m3_q2F_zneg_026_cell000.2, root088_m3_q2F_zneg_026_cell001.1, root088_m3_q2F_zneg_026_cell001.2, root088_m3_q2F_zneg_026_cell002.1, root088_m3_q2F_zneg_026_cell002.2, root088_m3_q2F_zneg_026_cell003.1, root088_m3_q2F_zneg_026_cell003.2, root088_m3_q2F_zneg_026_cell004.1, root088_m3_q2F_zneg_026_cell004.2, root088_m3_q2F_zneg_026_cell005.1, root088_m3_q2F_zneg_026_cell005.2, root088_m3_q2F_zneg_026_cell006.1, root088_m3_q2F_zneg_026_cell006.2, root088_m3_q2F_zneg_026_cell007.1, root088_m3_q2F_zneg_026_cell007.2, root088_m3_q2F_zneg_026_cell008.1, root088_m3_q2F_zneg_026_cell008.2, root088_m3_q2F_zneg_026_cell009.1, root088_m3_q2F_zneg_026_cell009.2, root088_m3_q2F_zneg_026_cell010.1, root088_m3_q2F_zneg_026_cell010.2, root088_m3_q2F_zneg_026_cell011.1, root088_m3_q2F_zneg_026_cell011.2, Bool.true_and]

/-- Breakpoints of cells 324..335 of piece `zneg` (q = 2). -/
def q2F_zneg_027_b : List QF := [
  (-365, 256), (-3643, 2560), (-909, 640), (-3629, 2560),
  (-1811, 1280), (-723, 512), (-451, 320), (-3601, 2560),
  (-1797, 1280), (-3587, 2560), (-179, 128), (-3573, 2560),
  (-1783, 1280)]

private theorem root088_m3_q2F_zneg_027_cell000 :
    qlt (-365, 256) (-3643, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-365, 256) (-3643, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell001 :
    qlt (-3643, 2560) (-909, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3643, 2560) (-909, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell002 :
    qlt (-909, 640) (-3629, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-909, 640) (-3629, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell003 :
    qlt (-3629, 2560) (-1811, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3629, 2560) (-1811, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell004 :
    qlt (-1811, 1280) (-723, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1811, 1280) (-723, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell005 :
    qlt (-723, 512) (-451, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-723, 512) (-451, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell006 :
    qlt (-451, 320) (-3601, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-451, 320) (-3601, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell007 :
    qlt (-3601, 2560) (-1797, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3601, 2560) (-1797, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell008 :
    qlt (-1797, 1280) (-3587, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1797, 1280) (-3587, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell009 :
    qlt (-3587, 2560) (-179, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3587, 2560) (-179, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell010 :
    qlt (-179, 128) (-3573, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-179, 128) (-3573, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_027_cell011 :
    qlt (-3573, 2560) (-1783, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-3573, 2560) (-1783, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_027 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_027_b = true := by
  simp only [q2F_zneg_027_b, cellsOK, root088_m3_q2F_zneg_027_cell000.1, root088_m3_q2F_zneg_027_cell000.2, root088_m3_q2F_zneg_027_cell001.1, root088_m3_q2F_zneg_027_cell001.2, root088_m3_q2F_zneg_027_cell002.1, root088_m3_q2F_zneg_027_cell002.2, root088_m3_q2F_zneg_027_cell003.1, root088_m3_q2F_zneg_027_cell003.2, root088_m3_q2F_zneg_027_cell004.1, root088_m3_q2F_zneg_027_cell004.2, root088_m3_q2F_zneg_027_cell005.1, root088_m3_q2F_zneg_027_cell005.2, root088_m3_q2F_zneg_027_cell006.1, root088_m3_q2F_zneg_027_cell006.2, root088_m3_q2F_zneg_027_cell007.1, root088_m3_q2F_zneg_027_cell007.2, root088_m3_q2F_zneg_027_cell008.1, root088_m3_q2F_zneg_027_cell008.2, root088_m3_q2F_zneg_027_cell009.1, root088_m3_q2F_zneg_027_cell009.2, root088_m3_q2F_zneg_027_cell010.1, root088_m3_q2F_zneg_027_cell010.2, root088_m3_q2F_zneg_027_cell011.1, root088_m3_q2F_zneg_027_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
