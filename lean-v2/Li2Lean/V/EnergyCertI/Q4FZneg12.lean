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

/-- Breakpoints of cells 1008..1019 of piece `zneg` (q = 4). -/
def q4F_zneg_084_b : List QF := [
  (-4653, 5120), (-1159, 1280), (-4619, 5120), (-2301, 2560),
  (-917, 1024), (-571, 640), (-4551, 5120), (-2267, 2560),
  (-4517, 5120), (-225, 256), (-4483, 5120), (-2233, 2560),
  (-4449, 5120)]

private theorem root088_m3_q4F_zneg_084_cell000 :
    qlt (-4653, 5120) (-1159, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4653, 5120) (-1159, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell001 :
    qlt (-1159, 1280) (-4619, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1159, 1280) (-4619, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell002 :
    qlt (-4619, 5120) (-2301, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4619, 5120) (-2301, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell003 :
    qlt (-2301, 2560) (-917, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2301, 2560) (-917, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell004 :
    qlt (-917, 1024) (-571, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-917, 1024) (-571, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell005 :
    qlt (-571, 640) (-4551, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-571, 640) (-4551, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell006 :
    qlt (-4551, 5120) (-2267, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4551, 5120) (-2267, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell007 :
    qlt (-2267, 2560) (-4517, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2267, 2560) (-4517, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell008 :
    qlt (-4517, 5120) (-225, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4517, 5120) (-225, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell009 :
    qlt (-225, 256) (-4483, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-225, 256) (-4483, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell010 :
    qlt (-4483, 5120) (-2233, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4483, 5120) (-2233, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_084_cell011 :
    qlt (-2233, 2560) (-4449, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2233, 2560) (-4449, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_084 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_084_b = true := by
  simp only [q4F_zneg_084_b, cellsOK, root088_m3_q4F_zneg_084_cell000.1, root088_m3_q4F_zneg_084_cell000.2, root088_m3_q4F_zneg_084_cell001.1, root088_m3_q4F_zneg_084_cell001.2, root088_m3_q4F_zneg_084_cell002.1, root088_m3_q4F_zneg_084_cell002.2, root088_m3_q4F_zneg_084_cell003.1, root088_m3_q4F_zneg_084_cell003.2, root088_m3_q4F_zneg_084_cell004.1, root088_m3_q4F_zneg_084_cell004.2, root088_m3_q4F_zneg_084_cell005.1, root088_m3_q4F_zneg_084_cell005.2, root088_m3_q4F_zneg_084_cell006.1, root088_m3_q4F_zneg_084_cell006.2, root088_m3_q4F_zneg_084_cell007.1, root088_m3_q4F_zneg_084_cell007.2, root088_m3_q4F_zneg_084_cell008.1, root088_m3_q4F_zneg_084_cell008.2, root088_m3_q4F_zneg_084_cell009.1, root088_m3_q4F_zneg_084_cell009.2, root088_m3_q4F_zneg_084_cell010.1, root088_m3_q4F_zneg_084_cell010.2, root088_m3_q4F_zneg_084_cell011.1, root088_m3_q4F_zneg_084_cell011.2, Bool.true_and]

/-- Breakpoints of cells 1020..1031 of piece `zneg` (q = 4). -/
def q4F_zneg_085_b : List QF := [
  (-4449, 5120), (-277, 320), (-883, 1024), (-2199, 2560),
  (-4381, 5120), (-1091, 1280), (-4347, 5120), (-433, 512),
  (-4313, 5120), (-537, 640), (-4279, 5120), (-2131, 2560),
  (-849, 1024)]

private theorem root088_m3_q4F_zneg_085_cell000 :
    qlt (-4449, 5120) (-277, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4449, 5120) (-277, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell001 :
    qlt (-277, 320) (-883, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-277, 320) (-883, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell002 :
    qlt (-883, 1024) (-2199, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-883, 1024) (-2199, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell003 :
    qlt (-2199, 2560) (-4381, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2199, 2560) (-4381, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell004 :
    qlt (-4381, 5120) (-1091, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4381, 5120) (-1091, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell005 :
    qlt (-1091, 1280) (-4347, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1091, 1280) (-4347, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell006 :
    qlt (-4347, 5120) (-433, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4347, 5120) (-433, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell007 :
    qlt (-433, 512) (-4313, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-433, 512) (-4313, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell008 :
    qlt (-4313, 5120) (-537, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4313, 5120) (-537, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell009 :
    qlt (-537, 640) (-4279, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-537, 640) (-4279, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell010 :
    qlt (-4279, 5120) (-2131, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4279, 5120) (-2131, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_085_cell011 :
    qlt (-2131, 2560) (-849, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2131, 2560) (-849, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_085 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_085_b = true := by
  simp only [q4F_zneg_085_b, cellsOK, root088_m3_q4F_zneg_085_cell000.1, root088_m3_q4F_zneg_085_cell000.2, root088_m3_q4F_zneg_085_cell001.1, root088_m3_q4F_zneg_085_cell001.2, root088_m3_q4F_zneg_085_cell002.1, root088_m3_q4F_zneg_085_cell002.2, root088_m3_q4F_zneg_085_cell003.1, root088_m3_q4F_zneg_085_cell003.2, root088_m3_q4F_zneg_085_cell004.1, root088_m3_q4F_zneg_085_cell004.2, root088_m3_q4F_zneg_085_cell005.1, root088_m3_q4F_zneg_085_cell005.2, root088_m3_q4F_zneg_085_cell006.1, root088_m3_q4F_zneg_085_cell006.2, root088_m3_q4F_zneg_085_cell007.1, root088_m3_q4F_zneg_085_cell007.2, root088_m3_q4F_zneg_085_cell008.1, root088_m3_q4F_zneg_085_cell008.2, root088_m3_q4F_zneg_085_cell009.1, root088_m3_q4F_zneg_085_cell009.2, root088_m3_q4F_zneg_085_cell010.1, root088_m3_q4F_zneg_085_cell010.2, root088_m3_q4F_zneg_085_cell011.1, root088_m3_q4F_zneg_085_cell011.2, Bool.true_and]

/-- Breakpoints of cells 1032..1043 of piece `zneg` (q = 4). -/
def q4F_zneg_086_b : List QF := [
  (-849, 1024), (-1057, 1280), (-4211, 5120), (-2097, 2560),
  (-4177, 5120), (-13, 16), (-4143, 5120), (-2063, 2560),
  (-4109, 5120), (-1023, 1280), (-815, 1024), (-2029, 2560),
  (-4041, 5120)]

private theorem root088_m3_q4F_zneg_086_cell000 :
    qlt (-849, 1024) (-1057, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-849, 1024) (-1057, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell001 :
    qlt (-1057, 1280) (-4211, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1057, 1280) (-4211, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell002 :
    qlt (-4211, 5120) (-2097, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4211, 5120) (-2097, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell003 :
    qlt (-2097, 2560) (-4177, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2097, 2560) (-4177, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell004 :
    qlt (-4177, 5120) (-13, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4177, 5120) (-13, 16)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell005 :
    qlt (-13, 16) (-4143, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-13, 16) (-4143, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell006 :
    qlt (-4143, 5120) (-2063, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4143, 5120) (-2063, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell007 :
    qlt (-2063, 2560) (-4109, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2063, 2560) (-4109, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell008 :
    qlt (-4109, 5120) (-1023, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4109, 5120) (-1023, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell009 :
    qlt (-1023, 1280) (-815, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1023, 1280) (-815, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell010 :
    qlt (-815, 1024) (-2029, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-815, 1024) (-2029, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_086_cell011 :
    qlt (-2029, 2560) (-4041, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2029, 2560) (-4041, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_086 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_086_b = true := by
  simp only [q4F_zneg_086_b, cellsOK, root088_m3_q4F_zneg_086_cell000.1, root088_m3_q4F_zneg_086_cell000.2, root088_m3_q4F_zneg_086_cell001.1, root088_m3_q4F_zneg_086_cell001.2, root088_m3_q4F_zneg_086_cell002.1, root088_m3_q4F_zneg_086_cell002.2, root088_m3_q4F_zneg_086_cell003.1, root088_m3_q4F_zneg_086_cell003.2, root088_m3_q4F_zneg_086_cell004.1, root088_m3_q4F_zneg_086_cell004.2, root088_m3_q4F_zneg_086_cell005.1, root088_m3_q4F_zneg_086_cell005.2, root088_m3_q4F_zneg_086_cell006.1, root088_m3_q4F_zneg_086_cell006.2, root088_m3_q4F_zneg_086_cell007.1, root088_m3_q4F_zneg_086_cell007.2, root088_m3_q4F_zneg_086_cell008.1, root088_m3_q4F_zneg_086_cell008.2, root088_m3_q4F_zneg_086_cell009.1, root088_m3_q4F_zneg_086_cell009.2, root088_m3_q4F_zneg_086_cell010.1, root088_m3_q4F_zneg_086_cell010.2, root088_m3_q4F_zneg_086_cell011.1, root088_m3_q4F_zneg_086_cell011.2, Bool.true_and]

/-- Breakpoints of cells 1044..1055 of piece `zneg` (q = 4). -/
def q4F_zneg_087_b : List QF := [
  (-4041, 5120), (-503, 640), (-4007, 5120), (-399, 512),
  (-3973, 5120), (-989, 1280), (-3939, 5120), (-1961, 2560),
  (-781, 1024), (-243, 320), (-3871, 5120), (-1927, 2560),
  (-3837, 5120)]

private theorem root088_m3_q4F_zneg_087_cell000 :
    qlt (-4041, 5120) (-503, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4041, 5120) (-503, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell001 :
    qlt (-503, 640) (-4007, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-503, 640) (-4007, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell002 :
    qlt (-4007, 5120) (-399, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4007, 5120) (-399, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell003 :
    qlt (-399, 512) (-3973, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-399, 512) (-3973, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell004 :
    qlt (-3973, 5120) (-989, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3973, 5120) (-989, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell005 :
    qlt (-989, 1280) (-3939, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-989, 1280) (-3939, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell006 :
    qlt (-3939, 5120) (-1961, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3939, 5120) (-1961, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell007 :
    qlt (-1961, 2560) (-781, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1961, 2560) (-781, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell008 :
    qlt (-781, 1024) (-243, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-781, 1024) (-243, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell009 :
    qlt (-243, 320) (-3871, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-243, 320) (-3871, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell010 :
    qlt (-3871, 5120) (-1927, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3871, 5120) (-1927, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_087_cell011 :
    qlt (-1927, 2560) (-3837, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1927, 2560) (-3837, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_087 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_087_b = true := by
  simp only [q4F_zneg_087_b, cellsOK, root088_m3_q4F_zneg_087_cell000.1, root088_m3_q4F_zneg_087_cell000.2, root088_m3_q4F_zneg_087_cell001.1, root088_m3_q4F_zneg_087_cell001.2, root088_m3_q4F_zneg_087_cell002.1, root088_m3_q4F_zneg_087_cell002.2, root088_m3_q4F_zneg_087_cell003.1, root088_m3_q4F_zneg_087_cell003.2, root088_m3_q4F_zneg_087_cell004.1, root088_m3_q4F_zneg_087_cell004.2, root088_m3_q4F_zneg_087_cell005.1, root088_m3_q4F_zneg_087_cell005.2, root088_m3_q4F_zneg_087_cell006.1, root088_m3_q4F_zneg_087_cell006.2, root088_m3_q4F_zneg_087_cell007.1, root088_m3_q4F_zneg_087_cell007.2, root088_m3_q4F_zneg_087_cell008.1, root088_m3_q4F_zneg_087_cell008.2, root088_m3_q4F_zneg_087_cell009.1, root088_m3_q4F_zneg_087_cell009.2, root088_m3_q4F_zneg_087_cell010.1, root088_m3_q4F_zneg_087_cell010.2, root088_m3_q4F_zneg_087_cell011.1, root088_m3_q4F_zneg_087_cell011.2, Bool.true_and]

/-- Breakpoints of cells 1056..1067 of piece `zneg` (q = 4). -/
def q4F_zneg_088_b : List QF := [
  (-3837, 5120), (-191, 256), (-3803, 5120), (-1893, 2560),
  (-3769, 5120), (-469, 640), (-747, 1024), (-1859, 2560),
  (-3701, 5120), (-921, 1280), (-3667, 5120), (-365, 512),
  (-3633, 5120)]

private theorem root088_m3_q4F_zneg_088_cell000 :
    qlt (-3837, 5120) (-191, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3837, 5120) (-191, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell001 :
    qlt (-191, 256) (-3803, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-191, 256) (-3803, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell002 :
    qlt (-3803, 5120) (-1893, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3803, 5120) (-1893, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell003 :
    qlt (-1893, 2560) (-3769, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1893, 2560) (-3769, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell004 :
    qlt (-3769, 5120) (-469, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3769, 5120) (-469, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell005 :
    qlt (-469, 640) (-747, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-469, 640) (-747, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell006 :
    qlt (-747, 1024) (-1859, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-747, 1024) (-1859, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell007 :
    qlt (-1859, 2560) (-3701, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1859, 2560) (-3701, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell008 :
    qlt (-3701, 5120) (-921, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3701, 5120) (-921, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell009 :
    qlt (-921, 1280) (-3667, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-921, 1280) (-3667, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell010 :
    qlt (-3667, 5120) (-365, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3667, 5120) (-365, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_088_cell011 :
    qlt (-365, 512) (-3633, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-365, 512) (-3633, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_088 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_088_b = true := by
  simp only [q4F_zneg_088_b, cellsOK, root088_m3_q4F_zneg_088_cell000.1, root088_m3_q4F_zneg_088_cell000.2, root088_m3_q4F_zneg_088_cell001.1, root088_m3_q4F_zneg_088_cell001.2, root088_m3_q4F_zneg_088_cell002.1, root088_m3_q4F_zneg_088_cell002.2, root088_m3_q4F_zneg_088_cell003.1, root088_m3_q4F_zneg_088_cell003.2, root088_m3_q4F_zneg_088_cell004.1, root088_m3_q4F_zneg_088_cell004.2, root088_m3_q4F_zneg_088_cell005.1, root088_m3_q4F_zneg_088_cell005.2, root088_m3_q4F_zneg_088_cell006.1, root088_m3_q4F_zneg_088_cell006.2, root088_m3_q4F_zneg_088_cell007.1, root088_m3_q4F_zneg_088_cell007.2, root088_m3_q4F_zneg_088_cell008.1, root088_m3_q4F_zneg_088_cell008.2, root088_m3_q4F_zneg_088_cell009.1, root088_m3_q4F_zneg_088_cell009.2, root088_m3_q4F_zneg_088_cell010.1, root088_m3_q4F_zneg_088_cell010.2, root088_m3_q4F_zneg_088_cell011.1, root088_m3_q4F_zneg_088_cell011.2, Bool.true_and]

/-- Breakpoints of cells 1068..1079 of piece `zneg` (q = 4). -/
def q4F_zneg_089_b : List QF := [
  (-3633, 5120), (-113, 160), (-3599, 5120), (-1791, 2560),
  (-713, 1024), (-887, 1280), (-3531, 5120), (-1757, 2560),
  (-3497, 5120), (-87, 128), (-3463, 5120), (-1723, 2560),
  (-3429, 5120)]

private theorem root088_m3_q4F_zneg_089_cell000 :
    qlt (-3633, 5120) (-113, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3633, 5120) (-113, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell001 :
    qlt (-113, 160) (-3599, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-113, 160) (-3599, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell002 :
    qlt (-3599, 5120) (-1791, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3599, 5120) (-1791, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell003 :
    qlt (-1791, 2560) (-713, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1791, 2560) (-713, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell004 :
    qlt (-713, 1024) (-887, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-713, 1024) (-887, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell005 :
    qlt (-887, 1280) (-3531, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-887, 1280) (-3531, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell006 :
    qlt (-3531, 5120) (-1757, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3531, 5120) (-1757, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell007 :
    qlt (-1757, 2560) (-3497, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1757, 2560) (-3497, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell008 :
    qlt (-3497, 5120) (-87, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3497, 5120) (-87, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell009 :
    qlt (-87, 128) (-3463, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-87, 128) (-3463, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell010 :
    qlt (-3463, 5120) (-1723, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3463, 5120) (-1723, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_089_cell011 :
    qlt (-1723, 2560) (-3429, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1723, 2560) (-3429, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_089 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_089_b = true := by
  simp only [q4F_zneg_089_b, cellsOK, root088_m3_q4F_zneg_089_cell000.1, root088_m3_q4F_zneg_089_cell000.2, root088_m3_q4F_zneg_089_cell001.1, root088_m3_q4F_zneg_089_cell001.2, root088_m3_q4F_zneg_089_cell002.1, root088_m3_q4F_zneg_089_cell002.2, root088_m3_q4F_zneg_089_cell003.1, root088_m3_q4F_zneg_089_cell003.2, root088_m3_q4F_zneg_089_cell004.1, root088_m3_q4F_zneg_089_cell004.2, root088_m3_q4F_zneg_089_cell005.1, root088_m3_q4F_zneg_089_cell005.2, root088_m3_q4F_zneg_089_cell006.1, root088_m3_q4F_zneg_089_cell006.2, root088_m3_q4F_zneg_089_cell007.1, root088_m3_q4F_zneg_089_cell007.2, root088_m3_q4F_zneg_089_cell008.1, root088_m3_q4F_zneg_089_cell008.2, root088_m3_q4F_zneg_089_cell009.1, root088_m3_q4F_zneg_089_cell009.2, root088_m3_q4F_zneg_089_cell010.1, root088_m3_q4F_zneg_089_cell010.2, root088_m3_q4F_zneg_089_cell011.1, root088_m3_q4F_zneg_089_cell011.2, Bool.true_and]

/-- Breakpoints of cells 1080..1091 of piece `zneg` (q = 4). -/
def q4F_zneg_090_b : List QF := [
  (-3429, 5120), (-853, 1280), (-679, 1024), (-1689, 2560),
  (-3361, 5120), (-209, 320), (-3327, 5120), (-331, 512),
  (-3293, 5120), (-819, 1280), (-3259, 5120), (-1621, 2560),
  (-645, 1024)]

private theorem root088_m3_q4F_zneg_090_cell000 :
    qlt (-3429, 5120) (-853, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3429, 5120) (-853, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell001 :
    qlt (-853, 1280) (-679, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-853, 1280) (-679, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell002 :
    qlt (-679, 1024) (-1689, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-679, 1024) (-1689, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell003 :
    qlt (-1689, 2560) (-3361, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1689, 2560) (-3361, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell004 :
    qlt (-3361, 5120) (-209, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3361, 5120) (-209, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell005 :
    qlt (-209, 320) (-3327, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-209, 320) (-3327, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell006 :
    qlt (-3327, 5120) (-331, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3327, 5120) (-331, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell007 :
    qlt (-331, 512) (-3293, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-331, 512) (-3293, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell008 :
    qlt (-3293, 5120) (-819, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3293, 5120) (-819, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell009 :
    qlt (-819, 1280) (-3259, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-819, 1280) (-3259, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell010 :
    qlt (-3259, 5120) (-1621, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3259, 5120) (-1621, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_090_cell011 :
    qlt (-1621, 2560) (-645, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1621, 2560) (-645, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_090 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_090_b = true := by
  simp only [q4F_zneg_090_b, cellsOK, root088_m3_q4F_zneg_090_cell000.1, root088_m3_q4F_zneg_090_cell000.2, root088_m3_q4F_zneg_090_cell001.1, root088_m3_q4F_zneg_090_cell001.2, root088_m3_q4F_zneg_090_cell002.1, root088_m3_q4F_zneg_090_cell002.2, root088_m3_q4F_zneg_090_cell003.1, root088_m3_q4F_zneg_090_cell003.2, root088_m3_q4F_zneg_090_cell004.1, root088_m3_q4F_zneg_090_cell004.2, root088_m3_q4F_zneg_090_cell005.1, root088_m3_q4F_zneg_090_cell005.2, root088_m3_q4F_zneg_090_cell006.1, root088_m3_q4F_zneg_090_cell006.2, root088_m3_q4F_zneg_090_cell007.1, root088_m3_q4F_zneg_090_cell007.2, root088_m3_q4F_zneg_090_cell008.1, root088_m3_q4F_zneg_090_cell008.2, root088_m3_q4F_zneg_090_cell009.1, root088_m3_q4F_zneg_090_cell009.2, root088_m3_q4F_zneg_090_cell010.1, root088_m3_q4F_zneg_090_cell010.2, root088_m3_q4F_zneg_090_cell011.1, root088_m3_q4F_zneg_090_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
