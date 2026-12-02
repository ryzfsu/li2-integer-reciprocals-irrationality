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

/-- Breakpoints of cells 588..599 of piece `zneg` (q = 4). -/
def q4F_zneg_049_b : List QF := [
  (-11793, 5120), (-23, 10), (-11759, 5120), (-5871, 2560),
  (-2345, 1024), (-2927, 1280), (-11691, 5120), (-5837, 2560),
  (-11657, 5120), (-291, 128), (-11623, 5120), (-5803, 2560),
  (-11589, 5120)]

private theorem root088_m3_q4F_zneg_049_cell000 :
    qlt (-11793, 5120) (-23, 10) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11793, 5120) (-23, 10)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell001 :
    qlt (-23, 10) (-11759, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-23, 10) (-11759, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell002 :
    qlt (-11759, 5120) (-5871, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11759, 5120) (-5871, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell003 :
    qlt (-5871, 2560) (-2345, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5871, 2560) (-2345, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell004 :
    qlt (-2345, 1024) (-2927, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2345, 1024) (-2927, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell005 :
    qlt (-2927, 1280) (-11691, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2927, 1280) (-11691, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell006 :
    qlt (-11691, 5120) (-5837, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11691, 5120) (-5837, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell007 :
    qlt (-5837, 2560) (-11657, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5837, 2560) (-11657, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell008 :
    qlt (-11657, 5120) (-291, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11657, 5120) (-291, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell009 :
    qlt (-291, 128) (-11623, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-291, 128) (-11623, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell010 :
    qlt (-11623, 5120) (-5803, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11623, 5120) (-5803, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_049_cell011 :
    qlt (-5803, 2560) (-11589, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5803, 2560) (-11589, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_049 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_049_b = true := by
  simp only [q4F_zneg_049_b, cellsOK, root088_m3_q4F_zneg_049_cell000.1, root088_m3_q4F_zneg_049_cell000.2, root088_m3_q4F_zneg_049_cell001.1, root088_m3_q4F_zneg_049_cell001.2, root088_m3_q4F_zneg_049_cell002.1, root088_m3_q4F_zneg_049_cell002.2, root088_m3_q4F_zneg_049_cell003.1, root088_m3_q4F_zneg_049_cell003.2, root088_m3_q4F_zneg_049_cell004.1, root088_m3_q4F_zneg_049_cell004.2, root088_m3_q4F_zneg_049_cell005.1, root088_m3_q4F_zneg_049_cell005.2, root088_m3_q4F_zneg_049_cell006.1, root088_m3_q4F_zneg_049_cell006.2, root088_m3_q4F_zneg_049_cell007.1, root088_m3_q4F_zneg_049_cell007.2, root088_m3_q4F_zneg_049_cell008.1, root088_m3_q4F_zneg_049_cell008.2, root088_m3_q4F_zneg_049_cell009.1, root088_m3_q4F_zneg_049_cell009.2, root088_m3_q4F_zneg_049_cell010.1, root088_m3_q4F_zneg_049_cell010.2, root088_m3_q4F_zneg_049_cell011.1, root088_m3_q4F_zneg_049_cell011.2, Bool.true_and]

/-- Breakpoints of cells 600..611 of piece `zneg` (q = 4). -/
def q4F_zneg_050_b : List QF := [
  (-11589, 5120), (-2893, 1280), (-2311, 1024), (-5769, 2560),
  (-11521, 5120), (-719, 320), (-11487, 5120), (-1147, 512),
  (-11453, 5120), (-2859, 1280), (-11419, 5120), (-5701, 2560),
  (-2277, 1024)]

private theorem root088_m3_q4F_zneg_050_cell000 :
    qlt (-11589, 5120) (-2893, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11589, 5120) (-2893, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell001 :
    qlt (-2893, 1280) (-2311, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2893, 1280) (-2311, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell002 :
    qlt (-2311, 1024) (-5769, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2311, 1024) (-5769, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell003 :
    qlt (-5769, 2560) (-11521, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5769, 2560) (-11521, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell004 :
    qlt (-11521, 5120) (-719, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11521, 5120) (-719, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell005 :
    qlt (-719, 320) (-11487, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-719, 320) (-11487, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell006 :
    qlt (-11487, 5120) (-1147, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11487, 5120) (-1147, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell007 :
    qlt (-1147, 512) (-11453, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1147, 512) (-11453, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell008 :
    qlt (-11453, 5120) (-2859, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11453, 5120) (-2859, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell009 :
    qlt (-2859, 1280) (-11419, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2859, 1280) (-11419, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell010 :
    qlt (-11419, 5120) (-5701, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11419, 5120) (-5701, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_050_cell011 :
    qlt (-5701, 2560) (-2277, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5701, 2560) (-2277, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_050 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_050_b = true := by
  simp only [q4F_zneg_050_b, cellsOK, root088_m3_q4F_zneg_050_cell000.1, root088_m3_q4F_zneg_050_cell000.2, root088_m3_q4F_zneg_050_cell001.1, root088_m3_q4F_zneg_050_cell001.2, root088_m3_q4F_zneg_050_cell002.1, root088_m3_q4F_zneg_050_cell002.2, root088_m3_q4F_zneg_050_cell003.1, root088_m3_q4F_zneg_050_cell003.2, root088_m3_q4F_zneg_050_cell004.1, root088_m3_q4F_zneg_050_cell004.2, root088_m3_q4F_zneg_050_cell005.1, root088_m3_q4F_zneg_050_cell005.2, root088_m3_q4F_zneg_050_cell006.1, root088_m3_q4F_zneg_050_cell006.2, root088_m3_q4F_zneg_050_cell007.1, root088_m3_q4F_zneg_050_cell007.2, root088_m3_q4F_zneg_050_cell008.1, root088_m3_q4F_zneg_050_cell008.2, root088_m3_q4F_zneg_050_cell009.1, root088_m3_q4F_zneg_050_cell009.2, root088_m3_q4F_zneg_050_cell010.1, root088_m3_q4F_zneg_050_cell010.2, root088_m3_q4F_zneg_050_cell011.1, root088_m3_q4F_zneg_050_cell011.2, Bool.true_and]

/-- Breakpoints of cells 612..623 of piece `zneg` (q = 4). -/
def q4F_zneg_051_b : List QF := [
  (-2277, 1024), (-1421, 640), (-11351, 5120), (-5667, 2560),
  (-11317, 5120), (-565, 256), (-11283, 5120), (-5633, 2560),
  (-11249, 5120), (-351, 160), (-2243, 1024), (-5599, 2560),
  (-11181, 5120)]

private theorem root088_m3_q4F_zneg_051_cell000 :
    qlt (-2277, 1024) (-1421, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2277, 1024) (-1421, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell001 :
    qlt (-1421, 640) (-11351, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1421, 640) (-11351, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell002 :
    qlt (-11351, 5120) (-5667, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11351, 5120) (-5667, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell003 :
    qlt (-5667, 2560) (-11317, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5667, 2560) (-11317, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell004 :
    qlt (-11317, 5120) (-565, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11317, 5120) (-565, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell005 :
    qlt (-565, 256) (-11283, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-565, 256) (-11283, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell006 :
    qlt (-11283, 5120) (-5633, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11283, 5120) (-5633, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell007 :
    qlt (-5633, 2560) (-11249, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5633, 2560) (-11249, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell008 :
    qlt (-11249, 5120) (-351, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11249, 5120) (-351, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell009 :
    qlt (-351, 160) (-2243, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-351, 160) (-2243, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell010 :
    qlt (-2243, 1024) (-5599, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2243, 1024) (-5599, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_051_cell011 :
    qlt (-5599, 2560) (-11181, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5599, 2560) (-11181, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_051 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_051_b = true := by
  simp only [q4F_zneg_051_b, cellsOK, root088_m3_q4F_zneg_051_cell000.1, root088_m3_q4F_zneg_051_cell000.2, root088_m3_q4F_zneg_051_cell001.1, root088_m3_q4F_zneg_051_cell001.2, root088_m3_q4F_zneg_051_cell002.1, root088_m3_q4F_zneg_051_cell002.2, root088_m3_q4F_zneg_051_cell003.1, root088_m3_q4F_zneg_051_cell003.2, root088_m3_q4F_zneg_051_cell004.1, root088_m3_q4F_zneg_051_cell004.2, root088_m3_q4F_zneg_051_cell005.1, root088_m3_q4F_zneg_051_cell005.2, root088_m3_q4F_zneg_051_cell006.1, root088_m3_q4F_zneg_051_cell006.2, root088_m3_q4F_zneg_051_cell007.1, root088_m3_q4F_zneg_051_cell007.2, root088_m3_q4F_zneg_051_cell008.1, root088_m3_q4F_zneg_051_cell008.2, root088_m3_q4F_zneg_051_cell009.1, root088_m3_q4F_zneg_051_cell009.2, root088_m3_q4F_zneg_051_cell010.1, root088_m3_q4F_zneg_051_cell010.2, root088_m3_q4F_zneg_051_cell011.1, root088_m3_q4F_zneg_051_cell011.2, Bool.true_and]

/-- Breakpoints of cells 624..635 of piece `zneg` (q = 4). -/
def q4F_zneg_052_b : List QF := [
  (-11181, 5120), (-2791, 1280), (-11147, 5120), (-1113, 512),
  (-11113, 5120), (-1387, 640), (-11079, 5120), (-5531, 2560),
  (-2209, 1024), (-2757, 1280), (-11011, 5120), (-5497, 2560),
  (-10977, 5120)]

private theorem root088_m3_q4F_zneg_052_cell000 :
    qlt (-11181, 5120) (-2791, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11181, 5120) (-2791, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell001 :
    qlt (-2791, 1280) (-11147, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2791, 1280) (-11147, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell002 :
    qlt (-11147, 5120) (-1113, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11147, 5120) (-1113, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell003 :
    qlt (-1113, 512) (-11113, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1113, 512) (-11113, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell004 :
    qlt (-11113, 5120) (-1387, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11113, 5120) (-1387, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell005 :
    qlt (-1387, 640) (-11079, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1387, 640) (-11079, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell006 :
    qlt (-11079, 5120) (-5531, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11079, 5120) (-5531, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell007 :
    qlt (-5531, 2560) (-2209, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5531, 2560) (-2209, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell008 :
    qlt (-2209, 1024) (-2757, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2209, 1024) (-2757, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell009 :
    qlt (-2757, 1280) (-11011, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2757, 1280) (-11011, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell010 :
    qlt (-11011, 5120) (-5497, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-11011, 5120) (-5497, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_052_cell011 :
    qlt (-5497, 2560) (-10977, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5497, 2560) (-10977, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_052 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_052_b = true := by
  simp only [q4F_zneg_052_b, cellsOK, root088_m3_q4F_zneg_052_cell000.1, root088_m3_q4F_zneg_052_cell000.2, root088_m3_q4F_zneg_052_cell001.1, root088_m3_q4F_zneg_052_cell001.2, root088_m3_q4F_zneg_052_cell002.1, root088_m3_q4F_zneg_052_cell002.2, root088_m3_q4F_zneg_052_cell003.1, root088_m3_q4F_zneg_052_cell003.2, root088_m3_q4F_zneg_052_cell004.1, root088_m3_q4F_zneg_052_cell004.2, root088_m3_q4F_zneg_052_cell005.1, root088_m3_q4F_zneg_052_cell005.2, root088_m3_q4F_zneg_052_cell006.1, root088_m3_q4F_zneg_052_cell006.2, root088_m3_q4F_zneg_052_cell007.1, root088_m3_q4F_zneg_052_cell007.2, root088_m3_q4F_zneg_052_cell008.1, root088_m3_q4F_zneg_052_cell008.2, root088_m3_q4F_zneg_052_cell009.1, root088_m3_q4F_zneg_052_cell009.2, root088_m3_q4F_zneg_052_cell010.1, root088_m3_q4F_zneg_052_cell010.2, root088_m3_q4F_zneg_052_cell011.1, root088_m3_q4F_zneg_052_cell011.2, Bool.true_and]

/-- Breakpoints of cells 636..647 of piece `zneg` (q = 4). -/
def q4F_zneg_053_b : List QF := [
  (-10977, 5120), (-137, 64), (-10943, 5120), (-5463, 2560),
  (-10909, 5120), (-2723, 1280), (-2175, 1024), (-5429, 2560),
  (-10841, 5120), (-1353, 640), (-10807, 5120), (-1079, 512),
  (-10773, 5120)]

private theorem root088_m3_q4F_zneg_053_cell000 :
    qlt (-10977, 5120) (-137, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10977, 5120) (-137, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell001 :
    qlt (-137, 64) (-10943, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-137, 64) (-10943, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell002 :
    qlt (-10943, 5120) (-5463, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10943, 5120) (-5463, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell003 :
    qlt (-5463, 2560) (-10909, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5463, 2560) (-10909, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell004 :
    qlt (-10909, 5120) (-2723, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10909, 5120) (-2723, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell005 :
    qlt (-2723, 1280) (-2175, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2723, 1280) (-2175, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell006 :
    qlt (-2175, 1024) (-5429, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2175, 1024) (-5429, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell007 :
    qlt (-5429, 2560) (-10841, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5429, 2560) (-10841, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell008 :
    qlt (-10841, 5120) (-1353, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10841, 5120) (-1353, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell009 :
    qlt (-1353, 640) (-10807, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1353, 640) (-10807, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell010 :
    qlt (-10807, 5120) (-1079, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10807, 5120) (-1079, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_053_cell011 :
    qlt (-1079, 512) (-10773, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1079, 512) (-10773, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_053 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_053_b = true := by
  simp only [q4F_zneg_053_b, cellsOK, root088_m3_q4F_zneg_053_cell000.1, root088_m3_q4F_zneg_053_cell000.2, root088_m3_q4F_zneg_053_cell001.1, root088_m3_q4F_zneg_053_cell001.2, root088_m3_q4F_zneg_053_cell002.1, root088_m3_q4F_zneg_053_cell002.2, root088_m3_q4F_zneg_053_cell003.1, root088_m3_q4F_zneg_053_cell003.2, root088_m3_q4F_zneg_053_cell004.1, root088_m3_q4F_zneg_053_cell004.2, root088_m3_q4F_zneg_053_cell005.1, root088_m3_q4F_zneg_053_cell005.2, root088_m3_q4F_zneg_053_cell006.1, root088_m3_q4F_zneg_053_cell006.2, root088_m3_q4F_zneg_053_cell007.1, root088_m3_q4F_zneg_053_cell007.2, root088_m3_q4F_zneg_053_cell008.1, root088_m3_q4F_zneg_053_cell008.2, root088_m3_q4F_zneg_053_cell009.1, root088_m3_q4F_zneg_053_cell009.2, root088_m3_q4F_zneg_053_cell010.1, root088_m3_q4F_zneg_053_cell010.2, root088_m3_q4F_zneg_053_cell011.1, root088_m3_q4F_zneg_053_cell011.2, Bool.true_and]

/-- Breakpoints of cells 648..659 of piece `zneg` (q = 4). -/
def q4F_zneg_054_b : List QF := [
  (-10773, 5120), (-2689, 1280), (-10739, 5120), (-5361, 2560),
  (-2141, 1024), (-167, 80), (-10671, 5120), (-5327, 2560),
  (-10637, 5120), (-531, 256), (-10603, 5120), (-5293, 2560),
  (-10569, 5120)]

private theorem root088_m3_q4F_zneg_054_cell000 :
    qlt (-10773, 5120) (-2689, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10773, 5120) (-2689, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell001 :
    qlt (-2689, 1280) (-10739, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2689, 1280) (-10739, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell002 :
    qlt (-10739, 5120) (-5361, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10739, 5120) (-5361, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell003 :
    qlt (-5361, 2560) (-2141, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5361, 2560) (-2141, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell004 :
    qlt (-2141, 1024) (-167, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2141, 1024) (-167, 80)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell005 :
    qlt (-167, 80) (-10671, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-167, 80) (-10671, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell006 :
    qlt (-10671, 5120) (-5327, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10671, 5120) (-5327, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell007 :
    qlt (-5327, 2560) (-10637, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5327, 2560) (-10637, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell008 :
    qlt (-10637, 5120) (-531, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10637, 5120) (-531, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell009 :
    qlt (-531, 256) (-10603, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-531, 256) (-10603, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell010 :
    qlt (-10603, 5120) (-5293, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10603, 5120) (-5293, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_054_cell011 :
    qlt (-5293, 2560) (-10569, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5293, 2560) (-10569, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_054 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_054_b = true := by
  simp only [q4F_zneg_054_b, cellsOK, root088_m3_q4F_zneg_054_cell000.1, root088_m3_q4F_zneg_054_cell000.2, root088_m3_q4F_zneg_054_cell001.1, root088_m3_q4F_zneg_054_cell001.2, root088_m3_q4F_zneg_054_cell002.1, root088_m3_q4F_zneg_054_cell002.2, root088_m3_q4F_zneg_054_cell003.1, root088_m3_q4F_zneg_054_cell003.2, root088_m3_q4F_zneg_054_cell004.1, root088_m3_q4F_zneg_054_cell004.2, root088_m3_q4F_zneg_054_cell005.1, root088_m3_q4F_zneg_054_cell005.2, root088_m3_q4F_zneg_054_cell006.1, root088_m3_q4F_zneg_054_cell006.2, root088_m3_q4F_zneg_054_cell007.1, root088_m3_q4F_zneg_054_cell007.2, root088_m3_q4F_zneg_054_cell008.1, root088_m3_q4F_zneg_054_cell008.2, root088_m3_q4F_zneg_054_cell009.1, root088_m3_q4F_zneg_054_cell009.2, root088_m3_q4F_zneg_054_cell010.1, root088_m3_q4F_zneg_054_cell010.2, root088_m3_q4F_zneg_054_cell011.1, root088_m3_q4F_zneg_054_cell011.2, Bool.true_and]

/-- Breakpoints of cells 660..671 of piece `zneg` (q = 4). -/
def q4F_zneg_055_b : List QF := [
  (-10569, 5120), (-1319, 640), (-2107, 1024), (-5259, 2560),
  (-10501, 5120), (-2621, 1280), (-10467, 5120), (-1045, 512),
  (-10433, 5120), (-651, 320), (-10399, 5120), (-5191, 2560),
  (-2073, 1024)]

private theorem root088_m3_q4F_zneg_055_cell000 :
    qlt (-10569, 5120) (-1319, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10569, 5120) (-1319, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell001 :
    qlt (-1319, 640) (-2107, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1319, 640) (-2107, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell002 :
    qlt (-2107, 1024) (-5259, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2107, 1024) (-5259, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell003 :
    qlt (-5259, 2560) (-10501, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5259, 2560) (-10501, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell004 :
    qlt (-10501, 5120) (-2621, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10501, 5120) (-2621, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell005 :
    qlt (-2621, 1280) (-10467, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2621, 1280) (-10467, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell006 :
    qlt (-10467, 5120) (-1045, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10467, 5120) (-1045, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell007 :
    qlt (-1045, 512) (-10433, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1045, 512) (-10433, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell008 :
    qlt (-10433, 5120) (-651, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10433, 5120) (-651, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell009 :
    qlt (-651, 320) (-10399, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-651, 320) (-10399, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell010 :
    qlt (-10399, 5120) (-5191, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10399, 5120) (-5191, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_055_cell011 :
    qlt (-5191, 2560) (-2073, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5191, 2560) (-2073, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_055 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_055_b = true := by
  simp only [q4F_zneg_055_b, cellsOK, root088_m3_q4F_zneg_055_cell000.1, root088_m3_q4F_zneg_055_cell000.2, root088_m3_q4F_zneg_055_cell001.1, root088_m3_q4F_zneg_055_cell001.2, root088_m3_q4F_zneg_055_cell002.1, root088_m3_q4F_zneg_055_cell002.2, root088_m3_q4F_zneg_055_cell003.1, root088_m3_q4F_zneg_055_cell003.2, root088_m3_q4F_zneg_055_cell004.1, root088_m3_q4F_zneg_055_cell004.2, root088_m3_q4F_zneg_055_cell005.1, root088_m3_q4F_zneg_055_cell005.2, root088_m3_q4F_zneg_055_cell006.1, root088_m3_q4F_zneg_055_cell006.2, root088_m3_q4F_zneg_055_cell007.1, root088_m3_q4F_zneg_055_cell007.2, root088_m3_q4F_zneg_055_cell008.1, root088_m3_q4F_zneg_055_cell008.2, root088_m3_q4F_zneg_055_cell009.1, root088_m3_q4F_zneg_055_cell009.2, root088_m3_q4F_zneg_055_cell010.1, root088_m3_q4F_zneg_055_cell010.2, root088_m3_q4F_zneg_055_cell011.1, root088_m3_q4F_zneg_055_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
