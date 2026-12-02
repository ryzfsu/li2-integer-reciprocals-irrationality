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

/-- Breakpoints of cells 924..935 of piece `zneg` (q = 4). -/
def q4F_zneg_077_b : List QF := [
  (-6081, 5120), (-379, 320), (-6047, 5120), (-603, 512),
  (-6013, 5120), (-1499, 1280), (-5979, 5120), (-2981, 2560),
  (-1189, 1024), (-741, 640), (-5911, 5120), (-2947, 2560),
  (-5877, 5120)]

private theorem root088_m3_q4F_zneg_077_cell000 :
    qlt (-6081, 5120) (-379, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6081, 5120) (-379, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell001 :
    qlt (-379, 320) (-6047, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-379, 320) (-6047, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell002 :
    qlt (-6047, 5120) (-603, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6047, 5120) (-603, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell003 :
    qlt (-603, 512) (-6013, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-603, 512) (-6013, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell004 :
    qlt (-6013, 5120) (-1499, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-6013, 5120) (-1499, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell005 :
    qlt (-1499, 1280) (-5979, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1499, 1280) (-5979, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell006 :
    qlt (-5979, 5120) (-2981, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5979, 5120) (-2981, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell007 :
    qlt (-2981, 2560) (-1189, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2981, 2560) (-1189, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell008 :
    qlt (-1189, 1024) (-741, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1189, 1024) (-741, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell009 :
    qlt (-741, 640) (-5911, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-741, 640) (-5911, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell010 :
    qlt (-5911, 5120) (-2947, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5911, 5120) (-2947, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_077_cell011 :
    qlt (-2947, 2560) (-5877, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2947, 2560) (-5877, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_077 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_077_b = true := by
  simp only [q4F_zneg_077_b, cellsOK, root088_m3_q4F_zneg_077_cell000.1, root088_m3_q4F_zneg_077_cell000.2, root088_m3_q4F_zneg_077_cell001.1, root088_m3_q4F_zneg_077_cell001.2, root088_m3_q4F_zneg_077_cell002.1, root088_m3_q4F_zneg_077_cell002.2, root088_m3_q4F_zneg_077_cell003.1, root088_m3_q4F_zneg_077_cell003.2, root088_m3_q4F_zneg_077_cell004.1, root088_m3_q4F_zneg_077_cell004.2, root088_m3_q4F_zneg_077_cell005.1, root088_m3_q4F_zneg_077_cell005.2, root088_m3_q4F_zneg_077_cell006.1, root088_m3_q4F_zneg_077_cell006.2, root088_m3_q4F_zneg_077_cell007.1, root088_m3_q4F_zneg_077_cell007.2, root088_m3_q4F_zneg_077_cell008.1, root088_m3_q4F_zneg_077_cell008.2, root088_m3_q4F_zneg_077_cell009.1, root088_m3_q4F_zneg_077_cell009.2, root088_m3_q4F_zneg_077_cell010.1, root088_m3_q4F_zneg_077_cell010.2, root088_m3_q4F_zneg_077_cell011.1, root088_m3_q4F_zneg_077_cell011.2, Bool.true_and]

/-- Breakpoints of cells 936..947 of piece `zneg` (q = 4). -/
def q4F_zneg_078_b : List QF := [
  (-5877, 5120), (-293, 256), (-5843, 5120), (-2913, 2560),
  (-5809, 5120), (-181, 160), (-1155, 1024), (-2879, 2560),
  (-5741, 5120), (-1431, 1280), (-5707, 5120), (-569, 512),
  (-5673, 5120)]

private theorem root088_m3_q4F_zneg_078_cell000 :
    qlt (-5877, 5120) (-293, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5877, 5120) (-293, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell001 :
    qlt (-293, 256) (-5843, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-293, 256) (-5843, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell002 :
    qlt (-5843, 5120) (-2913, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5843, 5120) (-2913, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell003 :
    qlt (-2913, 2560) (-5809, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2913, 2560) (-5809, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell004 :
    qlt (-5809, 5120) (-181, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5809, 5120) (-181, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell005 :
    qlt (-181, 160) (-1155, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-181, 160) (-1155, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell006 :
    qlt (-1155, 1024) (-2879, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1155, 1024) (-2879, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell007 :
    qlt (-2879, 2560) (-5741, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2879, 2560) (-5741, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell008 :
    qlt (-5741, 5120) (-1431, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5741, 5120) (-1431, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell009 :
    qlt (-1431, 1280) (-5707, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1431, 1280) (-5707, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell010 :
    qlt (-5707, 5120) (-569, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5707, 5120) (-569, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_078_cell011 :
    qlt (-569, 512) (-5673, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-569, 512) (-5673, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_078 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_078_b = true := by
  simp only [q4F_zneg_078_b, cellsOK, root088_m3_q4F_zneg_078_cell000.1, root088_m3_q4F_zneg_078_cell000.2, root088_m3_q4F_zneg_078_cell001.1, root088_m3_q4F_zneg_078_cell001.2, root088_m3_q4F_zneg_078_cell002.1, root088_m3_q4F_zneg_078_cell002.2, root088_m3_q4F_zneg_078_cell003.1, root088_m3_q4F_zneg_078_cell003.2, root088_m3_q4F_zneg_078_cell004.1, root088_m3_q4F_zneg_078_cell004.2, root088_m3_q4F_zneg_078_cell005.1, root088_m3_q4F_zneg_078_cell005.2, root088_m3_q4F_zneg_078_cell006.1, root088_m3_q4F_zneg_078_cell006.2, root088_m3_q4F_zneg_078_cell007.1, root088_m3_q4F_zneg_078_cell007.2, root088_m3_q4F_zneg_078_cell008.1, root088_m3_q4F_zneg_078_cell008.2, root088_m3_q4F_zneg_078_cell009.1, root088_m3_q4F_zneg_078_cell009.2, root088_m3_q4F_zneg_078_cell010.1, root088_m3_q4F_zneg_078_cell010.2, root088_m3_q4F_zneg_078_cell011.1, root088_m3_q4F_zneg_078_cell011.2, Bool.true_and]

/-- Breakpoints of cells 948..959 of piece `zneg` (q = 4). -/
def q4F_zneg_079_b : List QF := [
  (-5673, 5120), (-707, 640), (-5639, 5120), (-2811, 2560),
  (-1121, 1024), (-1397, 1280), (-5571, 5120), (-2777, 2560),
  (-5537, 5120), (-69, 64), (-5503, 5120), (-2743, 2560),
  (-5469, 5120)]

private theorem root088_m3_q4F_zneg_079_cell000 :
    qlt (-5673, 5120) (-707, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5673, 5120) (-707, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell001 :
    qlt (-707, 640) (-5639, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-707, 640) (-5639, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell002 :
    qlt (-5639, 5120) (-2811, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5639, 5120) (-2811, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell003 :
    qlt (-2811, 2560) (-1121, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2811, 2560) (-1121, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell004 :
    qlt (-1121, 1024) (-1397, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1121, 1024) (-1397, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell005 :
    qlt (-1397, 1280) (-5571, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1397, 1280) (-5571, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell006 :
    qlt (-5571, 5120) (-2777, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5571, 5120) (-2777, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell007 :
    qlt (-2777, 2560) (-5537, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2777, 2560) (-5537, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell008 :
    qlt (-5537, 5120) (-69, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5537, 5120) (-69, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell009 :
    qlt (-69, 64) (-5503, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-69, 64) (-5503, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell010 :
    qlt (-5503, 5120) (-2743, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5503, 5120) (-2743, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_079_cell011 :
    qlt (-2743, 2560) (-5469, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2743, 2560) (-5469, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_079 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_079_b = true := by
  simp only [q4F_zneg_079_b, cellsOK, root088_m3_q4F_zneg_079_cell000.1, root088_m3_q4F_zneg_079_cell000.2, root088_m3_q4F_zneg_079_cell001.1, root088_m3_q4F_zneg_079_cell001.2, root088_m3_q4F_zneg_079_cell002.1, root088_m3_q4F_zneg_079_cell002.2, root088_m3_q4F_zneg_079_cell003.1, root088_m3_q4F_zneg_079_cell003.2, root088_m3_q4F_zneg_079_cell004.1, root088_m3_q4F_zneg_079_cell004.2, root088_m3_q4F_zneg_079_cell005.1, root088_m3_q4F_zneg_079_cell005.2, root088_m3_q4F_zneg_079_cell006.1, root088_m3_q4F_zneg_079_cell006.2, root088_m3_q4F_zneg_079_cell007.1, root088_m3_q4F_zneg_079_cell007.2, root088_m3_q4F_zneg_079_cell008.1, root088_m3_q4F_zneg_079_cell008.2, root088_m3_q4F_zneg_079_cell009.1, root088_m3_q4F_zneg_079_cell009.2, root088_m3_q4F_zneg_079_cell010.1, root088_m3_q4F_zneg_079_cell010.2, root088_m3_q4F_zneg_079_cell011.1, root088_m3_q4F_zneg_079_cell011.2, Bool.true_and]

/-- Breakpoints of cells 960..971 of piece `zneg` (q = 4). -/
def q4F_zneg_080_b : List QF := [
  (-5469, 5120), (-1363, 1280), (-1087, 1024), (-2709, 2560),
  (-5401, 5120), (-673, 640), (-5367, 5120), (-535, 512),
  (-5333, 5120), (-1329, 1280), (-5299, 5120), (-2641, 2560),
  (-1053, 1024)]

private theorem root088_m3_q4F_zneg_080_cell000 :
    qlt (-5469, 5120) (-1363, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5469, 5120) (-1363, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell001 :
    qlt (-1363, 1280) (-1087, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1363, 1280) (-1087, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell002 :
    qlt (-1087, 1024) (-2709, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1087, 1024) (-2709, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell003 :
    qlt (-2709, 2560) (-5401, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2709, 2560) (-5401, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell004 :
    qlt (-5401, 5120) (-673, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5401, 5120) (-673, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell005 :
    qlt (-673, 640) (-5367, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-673, 640) (-5367, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell006 :
    qlt (-5367, 5120) (-535, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5367, 5120) (-535, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell007 :
    qlt (-535, 512) (-5333, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-535, 512) (-5333, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell008 :
    qlt (-5333, 5120) (-1329, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5333, 5120) (-1329, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell009 :
    qlt (-1329, 1280) (-5299, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1329, 1280) (-5299, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell010 :
    qlt (-5299, 5120) (-2641, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5299, 5120) (-2641, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_080_cell011 :
    qlt (-2641, 2560) (-1053, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2641, 2560) (-1053, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_080 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_080_b = true := by
  simp only [q4F_zneg_080_b, cellsOK, root088_m3_q4F_zneg_080_cell000.1, root088_m3_q4F_zneg_080_cell000.2, root088_m3_q4F_zneg_080_cell001.1, root088_m3_q4F_zneg_080_cell001.2, root088_m3_q4F_zneg_080_cell002.1, root088_m3_q4F_zneg_080_cell002.2, root088_m3_q4F_zneg_080_cell003.1, root088_m3_q4F_zneg_080_cell003.2, root088_m3_q4F_zneg_080_cell004.1, root088_m3_q4F_zneg_080_cell004.2, root088_m3_q4F_zneg_080_cell005.1, root088_m3_q4F_zneg_080_cell005.2, root088_m3_q4F_zneg_080_cell006.1, root088_m3_q4F_zneg_080_cell006.2, root088_m3_q4F_zneg_080_cell007.1, root088_m3_q4F_zneg_080_cell007.2, root088_m3_q4F_zneg_080_cell008.1, root088_m3_q4F_zneg_080_cell008.2, root088_m3_q4F_zneg_080_cell009.1, root088_m3_q4F_zneg_080_cell009.2, root088_m3_q4F_zneg_080_cell010.1, root088_m3_q4F_zneg_080_cell010.2, root088_m3_q4F_zneg_080_cell011.1, root088_m3_q4F_zneg_080_cell011.2, Bool.true_and]

/-- Breakpoints of cells 972..983 of piece `zneg` (q = 4). -/
def q4F_zneg_081_b : List QF := [
  (-1053, 1024), (-41, 40), (-5231, 5120), (-2607, 2560),
  (-5197, 5120), (-259, 256), (-5163, 5120), (-2573, 2560),
  (-5129, 5120), (-639, 640), (-1019, 1024), (-2539, 2560),
  (-5061, 5120)]

private theorem root088_m3_q4F_zneg_081_cell000 :
    qlt (-1053, 1024) (-41, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1053, 1024) (-41, 40)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell001 :
    qlt (-41, 40) (-5231, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-41, 40) (-5231, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell002 :
    qlt (-5231, 5120) (-2607, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5231, 5120) (-2607, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell003 :
    qlt (-2607, 2560) (-5197, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2607, 2560) (-5197, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell004 :
    qlt (-5197, 5120) (-259, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5197, 5120) (-259, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell005 :
    qlt (-259, 256) (-5163, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-259, 256) (-5163, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell006 :
    qlt (-5163, 5120) (-2573, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5163, 5120) (-2573, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell007 :
    qlt (-2573, 2560) (-5129, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2573, 2560) (-5129, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell008 :
    qlt (-5129, 5120) (-639, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5129, 5120) (-639, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell009 :
    qlt (-639, 640) (-1019, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-639, 640) (-1019, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell010 :
    qlt (-1019, 1024) (-2539, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1019, 1024) (-2539, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_081_cell011 :
    qlt (-2539, 2560) (-5061, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2539, 2560) (-5061, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_081 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_081_b = true := by
  simp only [q4F_zneg_081_b, cellsOK, root088_m3_q4F_zneg_081_cell000.1, root088_m3_q4F_zneg_081_cell000.2, root088_m3_q4F_zneg_081_cell001.1, root088_m3_q4F_zneg_081_cell001.2, root088_m3_q4F_zneg_081_cell002.1, root088_m3_q4F_zneg_081_cell002.2, root088_m3_q4F_zneg_081_cell003.1, root088_m3_q4F_zneg_081_cell003.2, root088_m3_q4F_zneg_081_cell004.1, root088_m3_q4F_zneg_081_cell004.2, root088_m3_q4F_zneg_081_cell005.1, root088_m3_q4F_zneg_081_cell005.2, root088_m3_q4F_zneg_081_cell006.1, root088_m3_q4F_zneg_081_cell006.2, root088_m3_q4F_zneg_081_cell007.1, root088_m3_q4F_zneg_081_cell007.2, root088_m3_q4F_zneg_081_cell008.1, root088_m3_q4F_zneg_081_cell008.2, root088_m3_q4F_zneg_081_cell009.1, root088_m3_q4F_zneg_081_cell009.2, root088_m3_q4F_zneg_081_cell010.1, root088_m3_q4F_zneg_081_cell010.2, root088_m3_q4F_zneg_081_cell011.1, root088_m3_q4F_zneg_081_cell011.2, Bool.true_and]

/-- Breakpoints of cells 984..995 of piece `zneg` (q = 4). -/
def q4F_zneg_082_b : List QF := [
  (-5061, 5120), (-1261, 1280), (-5027, 5120), (-501, 512),
  (-4993, 5120), (-311, 320), (-4959, 5120), (-2471, 2560),
  (-985, 1024), (-1227, 1280), (-4891, 5120), (-2437, 2560),
  (-4857, 5120)]

private theorem root088_m3_q4F_zneg_082_cell000 :
    qlt (-5061, 5120) (-1261, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5061, 5120) (-1261, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell001 :
    qlt (-1261, 1280) (-5027, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1261, 1280) (-5027, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell002 :
    qlt (-5027, 5120) (-501, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5027, 5120) (-501, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell003 :
    qlt (-501, 512) (-4993, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-501, 512) (-4993, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell004 :
    qlt (-4993, 5120) (-311, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4993, 5120) (-311, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell005 :
    qlt (-311, 320) (-4959, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-311, 320) (-4959, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell006 :
    qlt (-4959, 5120) (-2471, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4959, 5120) (-2471, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell007 :
    qlt (-2471, 2560) (-985, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2471, 2560) (-985, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell008 :
    qlt (-985, 1024) (-1227, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-985, 1024) (-1227, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell009 :
    qlt (-1227, 1280) (-4891, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1227, 1280) (-4891, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell010 :
    qlt (-4891, 5120) (-2437, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4891, 5120) (-2437, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_082_cell011 :
    qlt (-2437, 2560) (-4857, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2437, 2560) (-4857, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_082 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_082_b = true := by
  simp only [q4F_zneg_082_b, cellsOK, root088_m3_q4F_zneg_082_cell000.1, root088_m3_q4F_zneg_082_cell000.2, root088_m3_q4F_zneg_082_cell001.1, root088_m3_q4F_zneg_082_cell001.2, root088_m3_q4F_zneg_082_cell002.1, root088_m3_q4F_zneg_082_cell002.2, root088_m3_q4F_zneg_082_cell003.1, root088_m3_q4F_zneg_082_cell003.2, root088_m3_q4F_zneg_082_cell004.1, root088_m3_q4F_zneg_082_cell004.2, root088_m3_q4F_zneg_082_cell005.1, root088_m3_q4F_zneg_082_cell005.2, root088_m3_q4F_zneg_082_cell006.1, root088_m3_q4F_zneg_082_cell006.2, root088_m3_q4F_zneg_082_cell007.1, root088_m3_q4F_zneg_082_cell007.2, root088_m3_q4F_zneg_082_cell008.1, root088_m3_q4F_zneg_082_cell008.2, root088_m3_q4F_zneg_082_cell009.1, root088_m3_q4F_zneg_082_cell009.2, root088_m3_q4F_zneg_082_cell010.1, root088_m3_q4F_zneg_082_cell010.2, root088_m3_q4F_zneg_082_cell011.1, root088_m3_q4F_zneg_082_cell011.2, Bool.true_and]

/-- Breakpoints of cells 996..1007 of piece `zneg` (q = 4). -/
def q4F_zneg_083_b : List QF := [
  (-4857, 5120), (-121, 128), (-4823, 5120), (-2403, 2560),
  (-4789, 5120), (-1193, 1280), (-951, 1024), (-2369, 2560),
  (-4721, 5120), (-147, 160), (-4687, 5120), (-467, 512),
  (-4653, 5120)]

private theorem root088_m3_q4F_zneg_083_cell000 :
    qlt (-4857, 5120) (-121, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4857, 5120) (-121, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell001 :
    qlt (-121, 128) (-4823, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-121, 128) (-4823, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell002 :
    qlt (-4823, 5120) (-2403, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4823, 5120) (-2403, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell003 :
    qlt (-2403, 2560) (-4789, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2403, 2560) (-4789, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell004 :
    qlt (-4789, 5120) (-1193, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4789, 5120) (-1193, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell005 :
    qlt (-1193, 1280) (-951, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1193, 1280) (-951, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell006 :
    qlt (-951, 1024) (-2369, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-951, 1024) (-2369, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell007 :
    qlt (-2369, 2560) (-4721, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2369, 2560) (-4721, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell008 :
    qlt (-4721, 5120) (-147, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4721, 5120) (-147, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell009 :
    qlt (-147, 160) (-4687, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-147, 160) (-4687, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell010 :
    qlt (-4687, 5120) (-467, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4687, 5120) (-467, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_083_cell011 :
    qlt (-467, 512) (-4653, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-467, 512) (-4653, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_083 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_083_b = true := by
  simp only [q4F_zneg_083_b, cellsOK, root088_m3_q4F_zneg_083_cell000.1, root088_m3_q4F_zneg_083_cell000.2, root088_m3_q4F_zneg_083_cell001.1, root088_m3_q4F_zneg_083_cell001.2, root088_m3_q4F_zneg_083_cell002.1, root088_m3_q4F_zneg_083_cell002.2, root088_m3_q4F_zneg_083_cell003.1, root088_m3_q4F_zneg_083_cell003.2, root088_m3_q4F_zneg_083_cell004.1, root088_m3_q4F_zneg_083_cell004.2, root088_m3_q4F_zneg_083_cell005.1, root088_m3_q4F_zneg_083_cell005.2, root088_m3_q4F_zneg_083_cell006.1, root088_m3_q4F_zneg_083_cell006.2, root088_m3_q4F_zneg_083_cell007.1, root088_m3_q4F_zneg_083_cell007.2, root088_m3_q4F_zneg_083_cell008.1, root088_m3_q4F_zneg_083_cell008.2, root088_m3_q4F_zneg_083_cell009.1, root088_m3_q4F_zneg_083_cell009.2, root088_m3_q4F_zneg_083_cell010.1, root088_m3_q4F_zneg_083_cell010.2, root088_m3_q4F_zneg_083_cell011.1, root088_m3_q4F_zneg_083_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
