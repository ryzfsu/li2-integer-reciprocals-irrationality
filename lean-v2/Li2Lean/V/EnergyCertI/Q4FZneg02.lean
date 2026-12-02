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

/-- Breakpoints of cells 168..179 of piece `zneg` (q = 4). -/
def q4F_zneg_014_b : List QF := [
  (-18933, 5120), (-4729, 1280), (-18899, 5120), (-9441, 2560),
  (-3773, 1024), (-589, 160), (-18831, 5120), (-9407, 2560),
  (-18797, 5120), (-939, 256), (-18763, 5120), (-9373, 2560),
  (-18729, 5120)]

private theorem root088_m3_q4F_zneg_014_cell000 :
    qlt (-18933, 5120) (-4729, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18933, 5120) (-4729, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell001 :
    qlt (-4729, 1280) (-18899, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4729, 1280) (-18899, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell002 :
    qlt (-18899, 5120) (-9441, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18899, 5120) (-9441, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell003 :
    qlt (-9441, 2560) (-3773, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9441, 2560) (-3773, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell004 :
    qlt (-3773, 1024) (-589, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3773, 1024) (-589, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell005 :
    qlt (-589, 160) (-18831, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-589, 160) (-18831, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell006 :
    qlt (-18831, 5120) (-9407, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18831, 5120) (-9407, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell007 :
    qlt (-9407, 2560) (-18797, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9407, 2560) (-18797, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell008 :
    qlt (-18797, 5120) (-939, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18797, 5120) (-939, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell009 :
    qlt (-939, 256) (-18763, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-939, 256) (-18763, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell010 :
    qlt (-18763, 5120) (-9373, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18763, 5120) (-9373, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_014_cell011 :
    qlt (-9373, 2560) (-18729, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9373, 2560) (-18729, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_014 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_014_b = true := by
  simp only [q4F_zneg_014_b, cellsOK, root088_m3_q4F_zneg_014_cell000.1, root088_m3_q4F_zneg_014_cell000.2, root088_m3_q4F_zneg_014_cell001.1, root088_m3_q4F_zneg_014_cell001.2, root088_m3_q4F_zneg_014_cell002.1, root088_m3_q4F_zneg_014_cell002.2, root088_m3_q4F_zneg_014_cell003.1, root088_m3_q4F_zneg_014_cell003.2, root088_m3_q4F_zneg_014_cell004.1, root088_m3_q4F_zneg_014_cell004.2, root088_m3_q4F_zneg_014_cell005.1, root088_m3_q4F_zneg_014_cell005.2, root088_m3_q4F_zneg_014_cell006.1, root088_m3_q4F_zneg_014_cell006.2, root088_m3_q4F_zneg_014_cell007.1, root088_m3_q4F_zneg_014_cell007.2, root088_m3_q4F_zneg_014_cell008.1, root088_m3_q4F_zneg_014_cell008.2, root088_m3_q4F_zneg_014_cell009.1, root088_m3_q4F_zneg_014_cell009.2, root088_m3_q4F_zneg_014_cell010.1, root088_m3_q4F_zneg_014_cell010.2, root088_m3_q4F_zneg_014_cell011.1, root088_m3_q4F_zneg_014_cell011.2, Bool.true_and]

/-- Breakpoints of cells 180..191 of piece `zneg` (q = 4). -/
def q4F_zneg_015_b : List QF := [
  (-18729, 5120), (-2339, 640), (-3739, 1024), (-9339, 2560),
  (-18661, 5120), (-4661, 1280), (-18627, 5120), (-1861, 512),
  (-18593, 5120), (-1161, 320), (-18559, 5120), (-9271, 2560),
  (-3705, 1024)]

private theorem root088_m3_q4F_zneg_015_cell000 :
    qlt (-18729, 5120) (-2339, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18729, 5120) (-2339, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell001 :
    qlt (-2339, 640) (-3739, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2339, 640) (-3739, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell002 :
    qlt (-3739, 1024) (-9339, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3739, 1024) (-9339, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell003 :
    qlt (-9339, 2560) (-18661, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9339, 2560) (-18661, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell004 :
    qlt (-18661, 5120) (-4661, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18661, 5120) (-4661, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell005 :
    qlt (-4661, 1280) (-18627, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4661, 1280) (-18627, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell006 :
    qlt (-18627, 5120) (-1861, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18627, 5120) (-1861, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell007 :
    qlt (-1861, 512) (-18593, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1861, 512) (-18593, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell008 :
    qlt (-18593, 5120) (-1161, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18593, 5120) (-1161, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell009 :
    qlt (-1161, 320) (-18559, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1161, 320) (-18559, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell010 :
    qlt (-18559, 5120) (-9271, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18559, 5120) (-9271, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_015_cell011 :
    qlt (-9271, 2560) (-3705, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9271, 2560) (-3705, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_015 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_015_b = true := by
  simp only [q4F_zneg_015_b, cellsOK, root088_m3_q4F_zneg_015_cell000.1, root088_m3_q4F_zneg_015_cell000.2, root088_m3_q4F_zneg_015_cell001.1, root088_m3_q4F_zneg_015_cell001.2, root088_m3_q4F_zneg_015_cell002.1, root088_m3_q4F_zneg_015_cell002.2, root088_m3_q4F_zneg_015_cell003.1, root088_m3_q4F_zneg_015_cell003.2, root088_m3_q4F_zneg_015_cell004.1, root088_m3_q4F_zneg_015_cell004.2, root088_m3_q4F_zneg_015_cell005.1, root088_m3_q4F_zneg_015_cell005.2, root088_m3_q4F_zneg_015_cell006.1, root088_m3_q4F_zneg_015_cell006.2, root088_m3_q4F_zneg_015_cell007.1, root088_m3_q4F_zneg_015_cell007.2, root088_m3_q4F_zneg_015_cell008.1, root088_m3_q4F_zneg_015_cell008.2, root088_m3_q4F_zneg_015_cell009.1, root088_m3_q4F_zneg_015_cell009.2, root088_m3_q4F_zneg_015_cell010.1, root088_m3_q4F_zneg_015_cell010.2, root088_m3_q4F_zneg_015_cell011.1, root088_m3_q4F_zneg_015_cell011.2, Bool.true_and]

/-- Breakpoints of cells 192..203 of piece `zneg` (q = 4). -/
def q4F_zneg_016_b : List QF := [
  (-3705, 1024), (-4627, 1280), (-18491, 5120), (-9237, 2560),
  (-18457, 5120), (-461, 128), (-18423, 5120), (-9203, 2560),
  (-18389, 5120), (-4593, 1280), (-3671, 1024), (-9169, 2560),
  (-18321, 5120)]

private theorem root088_m3_q4F_zneg_016_cell000 :
    qlt (-3705, 1024) (-4627, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3705, 1024) (-4627, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell001 :
    qlt (-4627, 1280) (-18491, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4627, 1280) (-18491, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell002 :
    qlt (-18491, 5120) (-9237, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18491, 5120) (-9237, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell003 :
    qlt (-9237, 2560) (-18457, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9237, 2560) (-18457, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell004 :
    qlt (-18457, 5120) (-461, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18457, 5120) (-461, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell005 :
    qlt (-461, 128) (-18423, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-461, 128) (-18423, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell006 :
    qlt (-18423, 5120) (-9203, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18423, 5120) (-9203, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell007 :
    qlt (-9203, 2560) (-18389, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9203, 2560) (-18389, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell008 :
    qlt (-18389, 5120) (-4593, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18389, 5120) (-4593, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell009 :
    qlt (-4593, 1280) (-3671, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4593, 1280) (-3671, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell010 :
    qlt (-3671, 1024) (-9169, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3671, 1024) (-9169, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_016_cell011 :
    qlt (-9169, 2560) (-18321, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9169, 2560) (-18321, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_016 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_016_b = true := by
  simp only [q4F_zneg_016_b, cellsOK, root088_m3_q4F_zneg_016_cell000.1, root088_m3_q4F_zneg_016_cell000.2, root088_m3_q4F_zneg_016_cell001.1, root088_m3_q4F_zneg_016_cell001.2, root088_m3_q4F_zneg_016_cell002.1, root088_m3_q4F_zneg_016_cell002.2, root088_m3_q4F_zneg_016_cell003.1, root088_m3_q4F_zneg_016_cell003.2, root088_m3_q4F_zneg_016_cell004.1, root088_m3_q4F_zneg_016_cell004.2, root088_m3_q4F_zneg_016_cell005.1, root088_m3_q4F_zneg_016_cell005.2, root088_m3_q4F_zneg_016_cell006.1, root088_m3_q4F_zneg_016_cell006.2, root088_m3_q4F_zneg_016_cell007.1, root088_m3_q4F_zneg_016_cell007.2, root088_m3_q4F_zneg_016_cell008.1, root088_m3_q4F_zneg_016_cell008.2, root088_m3_q4F_zneg_016_cell009.1, root088_m3_q4F_zneg_016_cell009.2, root088_m3_q4F_zneg_016_cell010.1, root088_m3_q4F_zneg_016_cell010.2, root088_m3_q4F_zneg_016_cell011.1, root088_m3_q4F_zneg_016_cell011.2, Bool.true_and]

/-- Breakpoints of cells 204..215 of piece `zneg` (q = 4). -/
def q4F_zneg_017_b : List QF := [
  (-18321, 5120), (-143, 40), (-18287, 5120), (-1827, 512),
  (-18253, 5120), (-4559, 1280), (-18219, 5120), (-9101, 2560),
  (-3637, 1024), (-2271, 640), (-18151, 5120), (-9067, 2560),
  (-18117, 5120)]

private theorem root088_m3_q4F_zneg_017_cell000 :
    qlt (-18321, 5120) (-143, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18321, 5120) (-143, 40)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell001 :
    qlt (-143, 40) (-18287, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-143, 40) (-18287, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell002 :
    qlt (-18287, 5120) (-1827, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18287, 5120) (-1827, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell003 :
    qlt (-1827, 512) (-18253, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1827, 512) (-18253, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell004 :
    qlt (-18253, 5120) (-4559, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18253, 5120) (-4559, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell005 :
    qlt (-4559, 1280) (-18219, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4559, 1280) (-18219, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell006 :
    qlt (-18219, 5120) (-9101, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18219, 5120) (-9101, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell007 :
    qlt (-9101, 2560) (-3637, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9101, 2560) (-3637, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell008 :
    qlt (-3637, 1024) (-2271, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3637, 1024) (-2271, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell009 :
    qlt (-2271, 640) (-18151, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2271, 640) (-18151, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell010 :
    qlt (-18151, 5120) (-9067, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18151, 5120) (-9067, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_017_cell011 :
    qlt (-9067, 2560) (-18117, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9067, 2560) (-18117, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_017 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_017_b = true := by
  simp only [q4F_zneg_017_b, cellsOK, root088_m3_q4F_zneg_017_cell000.1, root088_m3_q4F_zneg_017_cell000.2, root088_m3_q4F_zneg_017_cell001.1, root088_m3_q4F_zneg_017_cell001.2, root088_m3_q4F_zneg_017_cell002.1, root088_m3_q4F_zneg_017_cell002.2, root088_m3_q4F_zneg_017_cell003.1, root088_m3_q4F_zneg_017_cell003.2, root088_m3_q4F_zneg_017_cell004.1, root088_m3_q4F_zneg_017_cell004.2, root088_m3_q4F_zneg_017_cell005.1, root088_m3_q4F_zneg_017_cell005.2, root088_m3_q4F_zneg_017_cell006.1, root088_m3_q4F_zneg_017_cell006.2, root088_m3_q4F_zneg_017_cell007.1, root088_m3_q4F_zneg_017_cell007.2, root088_m3_q4F_zneg_017_cell008.1, root088_m3_q4F_zneg_017_cell008.2, root088_m3_q4F_zneg_017_cell009.1, root088_m3_q4F_zneg_017_cell009.2, root088_m3_q4F_zneg_017_cell010.1, root088_m3_q4F_zneg_017_cell010.2, root088_m3_q4F_zneg_017_cell011.1, root088_m3_q4F_zneg_017_cell011.2, Bool.true_and]

/-- Breakpoints of cells 216..227 of piece `zneg` (q = 4). -/
def q4F_zneg_018_b : List QF := [
  (-18117, 5120), (-905, 256), (-18083, 5120), (-9033, 2560),
  (-18049, 5120), (-1127, 320), (-3603, 1024), (-8999, 2560),
  (-17981, 5120), (-4491, 1280), (-17947, 5120), (-1793, 512),
  (-17913, 5120)]

private theorem root088_m3_q4F_zneg_018_cell000 :
    qlt (-18117, 5120) (-905, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18117, 5120) (-905, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell001 :
    qlt (-905, 256) (-18083, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-905, 256) (-18083, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell002 :
    qlt (-18083, 5120) (-9033, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18083, 5120) (-9033, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell003 :
    qlt (-9033, 2560) (-18049, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-9033, 2560) (-18049, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell004 :
    qlt (-18049, 5120) (-1127, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-18049, 5120) (-1127, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell005 :
    qlt (-1127, 320) (-3603, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1127, 320) (-3603, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell006 :
    qlt (-3603, 1024) (-8999, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3603, 1024) (-8999, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell007 :
    qlt (-8999, 2560) (-17981, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8999, 2560) (-17981, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell008 :
    qlt (-17981, 5120) (-4491, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17981, 5120) (-4491, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell009 :
    qlt (-4491, 1280) (-17947, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4491, 1280) (-17947, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell010 :
    qlt (-17947, 5120) (-1793, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17947, 5120) (-1793, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_018_cell011 :
    qlt (-1793, 512) (-17913, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1793, 512) (-17913, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_018 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_018_b = true := by
  simp only [q4F_zneg_018_b, cellsOK, root088_m3_q4F_zneg_018_cell000.1, root088_m3_q4F_zneg_018_cell000.2, root088_m3_q4F_zneg_018_cell001.1, root088_m3_q4F_zneg_018_cell001.2, root088_m3_q4F_zneg_018_cell002.1, root088_m3_q4F_zneg_018_cell002.2, root088_m3_q4F_zneg_018_cell003.1, root088_m3_q4F_zneg_018_cell003.2, root088_m3_q4F_zneg_018_cell004.1, root088_m3_q4F_zneg_018_cell004.2, root088_m3_q4F_zneg_018_cell005.1, root088_m3_q4F_zneg_018_cell005.2, root088_m3_q4F_zneg_018_cell006.1, root088_m3_q4F_zneg_018_cell006.2, root088_m3_q4F_zneg_018_cell007.1, root088_m3_q4F_zneg_018_cell007.2, root088_m3_q4F_zneg_018_cell008.1, root088_m3_q4F_zneg_018_cell008.2, root088_m3_q4F_zneg_018_cell009.1, root088_m3_q4F_zneg_018_cell009.2, root088_m3_q4F_zneg_018_cell010.1, root088_m3_q4F_zneg_018_cell010.2, root088_m3_q4F_zneg_018_cell011.1, root088_m3_q4F_zneg_018_cell011.2, Bool.true_and]

/-- Breakpoints of cells 228..239 of piece `zneg` (q = 4). -/
def q4F_zneg_019_b : List QF := [
  (-17913, 5120), (-2237, 640), (-17879, 5120), (-8931, 2560),
  (-3569, 1024), (-4457, 1280), (-17811, 5120), (-8897, 2560),
  (-17777, 5120), (-111, 32), (-17743, 5120), (-8863, 2560),
  (-17709, 5120)]

private theorem root088_m3_q4F_zneg_019_cell000 :
    qlt (-17913, 5120) (-2237, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17913, 5120) (-2237, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell001 :
    qlt (-2237, 640) (-17879, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2237, 640) (-17879, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell002 :
    qlt (-17879, 5120) (-8931, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17879, 5120) (-8931, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell003 :
    qlt (-8931, 2560) (-3569, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8931, 2560) (-3569, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell004 :
    qlt (-3569, 1024) (-4457, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3569, 1024) (-4457, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell005 :
    qlt (-4457, 1280) (-17811, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4457, 1280) (-17811, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell006 :
    qlt (-17811, 5120) (-8897, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17811, 5120) (-8897, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell007 :
    qlt (-8897, 2560) (-17777, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8897, 2560) (-17777, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell008 :
    qlt (-17777, 5120) (-111, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17777, 5120) (-111, 32)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell009 :
    qlt (-111, 32) (-17743, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-111, 32) (-17743, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell010 :
    qlt (-17743, 5120) (-8863, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17743, 5120) (-8863, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_019_cell011 :
    qlt (-8863, 2560) (-17709, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8863, 2560) (-17709, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_019 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_019_b = true := by
  simp only [q4F_zneg_019_b, cellsOK, root088_m3_q4F_zneg_019_cell000.1, root088_m3_q4F_zneg_019_cell000.2, root088_m3_q4F_zneg_019_cell001.1, root088_m3_q4F_zneg_019_cell001.2, root088_m3_q4F_zneg_019_cell002.1, root088_m3_q4F_zneg_019_cell002.2, root088_m3_q4F_zneg_019_cell003.1, root088_m3_q4F_zneg_019_cell003.2, root088_m3_q4F_zneg_019_cell004.1, root088_m3_q4F_zneg_019_cell004.2, root088_m3_q4F_zneg_019_cell005.1, root088_m3_q4F_zneg_019_cell005.2, root088_m3_q4F_zneg_019_cell006.1, root088_m3_q4F_zneg_019_cell006.2, root088_m3_q4F_zneg_019_cell007.1, root088_m3_q4F_zneg_019_cell007.2, root088_m3_q4F_zneg_019_cell008.1, root088_m3_q4F_zneg_019_cell008.2, root088_m3_q4F_zneg_019_cell009.1, root088_m3_q4F_zneg_019_cell009.2, root088_m3_q4F_zneg_019_cell010.1, root088_m3_q4F_zneg_019_cell010.2, root088_m3_q4F_zneg_019_cell011.1, root088_m3_q4F_zneg_019_cell011.2, Bool.true_and]

/-- Breakpoints of cells 240..251 of piece `zneg` (q = 4). -/
def q4F_zneg_020_b : List QF := [
  (-17709, 5120), (-4423, 1280), (-3535, 1024), (-8829, 2560),
  (-17641, 5120), (-2203, 640), (-17607, 5120), (-1759, 512),
  (-17573, 5120), (-4389, 1280), (-17539, 5120), (-8761, 2560),
  (-3501, 1024)]

private theorem root088_m3_q4F_zneg_020_cell000 :
    qlt (-17709, 5120) (-4423, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17709, 5120) (-4423, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell001 :
    qlt (-4423, 1280) (-3535, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4423, 1280) (-3535, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell002 :
    qlt (-3535, 1024) (-8829, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3535, 1024) (-8829, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell003 :
    qlt (-8829, 2560) (-17641, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8829, 2560) (-17641, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell004 :
    qlt (-17641, 5120) (-2203, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17641, 5120) (-2203, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell005 :
    qlt (-2203, 640) (-17607, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2203, 640) (-17607, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell006 :
    qlt (-17607, 5120) (-1759, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17607, 5120) (-1759, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell007 :
    qlt (-1759, 512) (-17573, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1759, 512) (-17573, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell008 :
    qlt (-17573, 5120) (-4389, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17573, 5120) (-4389, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell009 :
    qlt (-4389, 1280) (-17539, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4389, 1280) (-17539, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell010 :
    qlt (-17539, 5120) (-8761, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-17539, 5120) (-8761, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_020_cell011 :
    qlt (-8761, 2560) (-3501, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8761, 2560) (-3501, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_020 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_020_b = true := by
  simp only [q4F_zneg_020_b, cellsOK, root088_m3_q4F_zneg_020_cell000.1, root088_m3_q4F_zneg_020_cell000.2, root088_m3_q4F_zneg_020_cell001.1, root088_m3_q4F_zneg_020_cell001.2, root088_m3_q4F_zneg_020_cell002.1, root088_m3_q4F_zneg_020_cell002.2, root088_m3_q4F_zneg_020_cell003.1, root088_m3_q4F_zneg_020_cell003.2, root088_m3_q4F_zneg_020_cell004.1, root088_m3_q4F_zneg_020_cell004.2, root088_m3_q4F_zneg_020_cell005.1, root088_m3_q4F_zneg_020_cell005.2, root088_m3_q4F_zneg_020_cell006.1, root088_m3_q4F_zneg_020_cell006.2, root088_m3_q4F_zneg_020_cell007.1, root088_m3_q4F_zneg_020_cell007.2, root088_m3_q4F_zneg_020_cell008.1, root088_m3_q4F_zneg_020_cell008.2, root088_m3_q4F_zneg_020_cell009.1, root088_m3_q4F_zneg_020_cell009.2, root088_m3_q4F_zneg_020_cell010.1, root088_m3_q4F_zneg_020_cell010.2, root088_m3_q4F_zneg_020_cell011.1, root088_m3_q4F_zneg_020_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
