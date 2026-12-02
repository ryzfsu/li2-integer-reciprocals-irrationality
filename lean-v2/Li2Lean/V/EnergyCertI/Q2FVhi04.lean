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

/-- Breakpoints of cells 240..249 of piece `vhi` (q = 2). -/
def q2F_vhi_024_b : List QF := [
  (63, 80), (1009, 1280), (101, 128), (1011, 1280),
  (253, 320), (1013, 1280), (507, 640), (203, 256),
  (127, 160), (1017, 1280), (509, 640)]

private theorem root088_m3_q2F_vhi_024_cell000 :
    qlt (63, 80) (1009, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (63, 80) (1009, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell001 :
    qlt (1009, 1280) (101, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1009, 1280) (101, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell002 :
    qlt (101, 128) (1011, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (101, 128) (1011, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell003 :
    qlt (1011, 1280) (253, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1011, 1280) (253, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell004 :
    qlt (253, 320) (1013, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (253, 320) (1013, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell005 :
    qlt (1013, 1280) (507, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1013, 1280) (507, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell006 :
    qlt (507, 640) (203, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (507, 640) (203, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell007 :
    qlt (203, 256) (127, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (203, 256) (127, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell008 :
    qlt (127, 160) (1017, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (127, 160) (1017, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_024_cell009 :
    qlt (1017, 1280) (509, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1017, 1280) (509, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_024 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_024_b = true := by
  simp only [q2F_vhi_024_b, cellsOK, root088_m3_q2F_vhi_024_cell000.1, root088_m3_q2F_vhi_024_cell000.2, root088_m3_q2F_vhi_024_cell001.1, root088_m3_q2F_vhi_024_cell001.2, root088_m3_q2F_vhi_024_cell002.1, root088_m3_q2F_vhi_024_cell002.2, root088_m3_q2F_vhi_024_cell003.1, root088_m3_q2F_vhi_024_cell003.2, root088_m3_q2F_vhi_024_cell004.1, root088_m3_q2F_vhi_024_cell004.2, root088_m3_q2F_vhi_024_cell005.1, root088_m3_q2F_vhi_024_cell005.2, root088_m3_q2F_vhi_024_cell006.1, root088_m3_q2F_vhi_024_cell006.2, root088_m3_q2F_vhi_024_cell007.1, root088_m3_q2F_vhi_024_cell007.2, root088_m3_q2F_vhi_024_cell008.1, root088_m3_q2F_vhi_024_cell008.2, root088_m3_q2F_vhi_024_cell009.1, root088_m3_q2F_vhi_024_cell009.2, Bool.true_and]

/-- Breakpoints of cells 250..259 of piece `vhi` (q = 2). -/
def q2F_vhi_025_b : List QF := [
  (509, 640), (1019, 1280), (51, 64), (1021, 1280),
  (511, 640), (1023, 1280), (4, 5), (205, 256),
  (513, 640), (1027, 1280), (257, 320)]

private theorem root088_m3_q2F_vhi_025_cell000 :
    qlt (509, 640) (1019, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (509, 640) (1019, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell001 :
    qlt (1019, 1280) (51, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1019, 1280) (51, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell002 :
    qlt (51, 64) (1021, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (51, 64) (1021, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell003 :
    qlt (1021, 1280) (511, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1021, 1280) (511, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell004 :
    qlt (511, 640) (1023, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (511, 640) (1023, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell005 :
    qlt (1023, 1280) (4, 5) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1023, 1280) (4, 5)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell006 :
    qlt (4, 5) (205, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (4, 5) (205, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell007 :
    qlt (205, 256) (513, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (205, 256) (513, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell008 :
    qlt (513, 640) (1027, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (513, 640) (1027, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_025_cell009 :
    qlt (1027, 1280) (257, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1027, 1280) (257, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_025 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_025_b = true := by
  simp only [q2F_vhi_025_b, cellsOK, root088_m3_q2F_vhi_025_cell000.1, root088_m3_q2F_vhi_025_cell000.2, root088_m3_q2F_vhi_025_cell001.1, root088_m3_q2F_vhi_025_cell001.2, root088_m3_q2F_vhi_025_cell002.1, root088_m3_q2F_vhi_025_cell002.2, root088_m3_q2F_vhi_025_cell003.1, root088_m3_q2F_vhi_025_cell003.2, root088_m3_q2F_vhi_025_cell004.1, root088_m3_q2F_vhi_025_cell004.2, root088_m3_q2F_vhi_025_cell005.1, root088_m3_q2F_vhi_025_cell005.2, root088_m3_q2F_vhi_025_cell006.1, root088_m3_q2F_vhi_025_cell006.2, root088_m3_q2F_vhi_025_cell007.1, root088_m3_q2F_vhi_025_cell007.2, root088_m3_q2F_vhi_025_cell008.1, root088_m3_q2F_vhi_025_cell008.2, root088_m3_q2F_vhi_025_cell009.1, root088_m3_q2F_vhi_025_cell009.2, Bool.true_and]

/-- Breakpoints of cells 260..269 of piece `vhi` (q = 2). -/
def q2F_vhi_026_b : List QF := [
  (257, 320), (1029, 1280), (103, 128), (1031, 1280),
  (129, 160), (1033, 1280), (517, 640), (207, 256),
  (259, 320), (1037, 1280), (519, 640)]

private theorem root088_m3_q2F_vhi_026_cell000 :
    qlt (257, 320) (1029, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (257, 320) (1029, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell001 :
    qlt (1029, 1280) (103, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1029, 1280) (103, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell002 :
    qlt (103, 128) (1031, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (103, 128) (1031, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell003 :
    qlt (1031, 1280) (129, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1031, 1280) (129, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell004 :
    qlt (129, 160) (1033, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (129, 160) (1033, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell005 :
    qlt (1033, 1280) (517, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1033, 1280) (517, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell006 :
    qlt (517, 640) (207, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (517, 640) (207, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell007 :
    qlt (207, 256) (259, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (207, 256) (259, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell008 :
    qlt (259, 320) (1037, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (259, 320) (1037, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_026_cell009 :
    qlt (1037, 1280) (519, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1037, 1280) (519, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_026 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_026_b = true := by
  simp only [q2F_vhi_026_b, cellsOK, root088_m3_q2F_vhi_026_cell000.1, root088_m3_q2F_vhi_026_cell000.2, root088_m3_q2F_vhi_026_cell001.1, root088_m3_q2F_vhi_026_cell001.2, root088_m3_q2F_vhi_026_cell002.1, root088_m3_q2F_vhi_026_cell002.2, root088_m3_q2F_vhi_026_cell003.1, root088_m3_q2F_vhi_026_cell003.2, root088_m3_q2F_vhi_026_cell004.1, root088_m3_q2F_vhi_026_cell004.2, root088_m3_q2F_vhi_026_cell005.1, root088_m3_q2F_vhi_026_cell005.2, root088_m3_q2F_vhi_026_cell006.1, root088_m3_q2F_vhi_026_cell006.2, root088_m3_q2F_vhi_026_cell007.1, root088_m3_q2F_vhi_026_cell007.2, root088_m3_q2F_vhi_026_cell008.1, root088_m3_q2F_vhi_026_cell008.2, root088_m3_q2F_vhi_026_cell009.1, root088_m3_q2F_vhi_026_cell009.2, Bool.true_and]

/-- Breakpoints of cells 270..279 of piece `vhi` (q = 2). -/
def q2F_vhi_027_b : List QF := [
  (519, 640), (1039, 1280), (13, 16), (1041, 1280),
  (521, 640), (1043, 1280), (261, 320), (209, 256),
  (523, 640), (1047, 1280), (131, 160)]

private theorem root088_m3_q2F_vhi_027_cell000 :
    qlt (519, 640) (1039, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (519, 640) (1039, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell001 :
    qlt (1039, 1280) (13, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1039, 1280) (13, 16)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell002 :
    qlt (13, 16) (1041, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (13, 16) (1041, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell003 :
    qlt (1041, 1280) (521, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1041, 1280) (521, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell004 :
    qlt (521, 640) (1043, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (521, 640) (1043, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell005 :
    qlt (1043, 1280) (261, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1043, 1280) (261, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell006 :
    qlt (261, 320) (209, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (261, 320) (209, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell007 :
    qlt (209, 256) (523, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (209, 256) (523, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell008 :
    qlt (523, 640) (1047, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (523, 640) (1047, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_027_cell009 :
    qlt (1047, 1280) (131, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1047, 1280) (131, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_027 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_027_b = true := by
  simp only [q2F_vhi_027_b, cellsOK, root088_m3_q2F_vhi_027_cell000.1, root088_m3_q2F_vhi_027_cell000.2, root088_m3_q2F_vhi_027_cell001.1, root088_m3_q2F_vhi_027_cell001.2, root088_m3_q2F_vhi_027_cell002.1, root088_m3_q2F_vhi_027_cell002.2, root088_m3_q2F_vhi_027_cell003.1, root088_m3_q2F_vhi_027_cell003.2, root088_m3_q2F_vhi_027_cell004.1, root088_m3_q2F_vhi_027_cell004.2, root088_m3_q2F_vhi_027_cell005.1, root088_m3_q2F_vhi_027_cell005.2, root088_m3_q2F_vhi_027_cell006.1, root088_m3_q2F_vhi_027_cell006.2, root088_m3_q2F_vhi_027_cell007.1, root088_m3_q2F_vhi_027_cell007.2, root088_m3_q2F_vhi_027_cell008.1, root088_m3_q2F_vhi_027_cell008.2, root088_m3_q2F_vhi_027_cell009.1, root088_m3_q2F_vhi_027_cell009.2, Bool.true_and]

/-- Breakpoints of cells 280..289 of piece `vhi` (q = 2). -/
def q2F_vhi_028_b : List QF := [
  (131, 160), (1049, 1280), (105, 128), (1051, 1280),
  (263, 320), (1053, 1280), (527, 640), (211, 256),
  (33, 40), (1057, 1280), (529, 640)]

private theorem root088_m3_q2F_vhi_028_cell000 :
    qlt (131, 160) (1049, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (131, 160) (1049, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell001 :
    qlt (1049, 1280) (105, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1049, 1280) (105, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell002 :
    qlt (105, 128) (1051, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (105, 128) (1051, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell003 :
    qlt (1051, 1280) (263, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1051, 1280) (263, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell004 :
    qlt (263, 320) (1053, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (263, 320) (1053, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell005 :
    qlt (1053, 1280) (527, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1053, 1280) (527, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell006 :
    qlt (527, 640) (211, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (527, 640) (211, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell007 :
    qlt (211, 256) (33, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (211, 256) (33, 40)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell008 :
    qlt (33, 40) (1057, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (33, 40) (1057, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_028_cell009 :
    qlt (1057, 1280) (529, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1057, 1280) (529, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_028 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_028_b = true := by
  simp only [q2F_vhi_028_b, cellsOK, root088_m3_q2F_vhi_028_cell000.1, root088_m3_q2F_vhi_028_cell000.2, root088_m3_q2F_vhi_028_cell001.1, root088_m3_q2F_vhi_028_cell001.2, root088_m3_q2F_vhi_028_cell002.1, root088_m3_q2F_vhi_028_cell002.2, root088_m3_q2F_vhi_028_cell003.1, root088_m3_q2F_vhi_028_cell003.2, root088_m3_q2F_vhi_028_cell004.1, root088_m3_q2F_vhi_028_cell004.2, root088_m3_q2F_vhi_028_cell005.1, root088_m3_q2F_vhi_028_cell005.2, root088_m3_q2F_vhi_028_cell006.1, root088_m3_q2F_vhi_028_cell006.2, root088_m3_q2F_vhi_028_cell007.1, root088_m3_q2F_vhi_028_cell007.2, root088_m3_q2F_vhi_028_cell008.1, root088_m3_q2F_vhi_028_cell008.2, root088_m3_q2F_vhi_028_cell009.1, root088_m3_q2F_vhi_028_cell009.2, Bool.true_and]

/-- Breakpoints of cells 290..299 of piece `vhi` (q = 2). -/
def q2F_vhi_029_b : List QF := [
  (529, 640), (1059, 1280), (53, 64), (1061, 1280),
  (531, 640), (1063, 1280), (133, 160), (213, 256),
  (533, 640), (1067, 1280), (267, 320)]

private theorem root088_m3_q2F_vhi_029_cell000 :
    qlt (529, 640) (1059, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (529, 640) (1059, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell001 :
    qlt (1059, 1280) (53, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1059, 1280) (53, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell002 :
    qlt (53, 64) (1061, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (53, 64) (1061, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell003 :
    qlt (1061, 1280) (531, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1061, 1280) (531, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell004 :
    qlt (531, 640) (1063, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (531, 640) (1063, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell005 :
    qlt (1063, 1280) (133, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1063, 1280) (133, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell006 :
    qlt (133, 160) (213, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (133, 160) (213, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell007 :
    qlt (213, 256) (533, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (213, 256) (533, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell008 :
    qlt (533, 640) (1067, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (533, 640) (1067, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_029_cell009 :
    qlt (1067, 1280) (267, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1067, 1280) (267, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_029 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_029_b = true := by
  simp only [q2F_vhi_029_b, cellsOK, root088_m3_q2F_vhi_029_cell000.1, root088_m3_q2F_vhi_029_cell000.2, root088_m3_q2F_vhi_029_cell001.1, root088_m3_q2F_vhi_029_cell001.2, root088_m3_q2F_vhi_029_cell002.1, root088_m3_q2F_vhi_029_cell002.2, root088_m3_q2F_vhi_029_cell003.1, root088_m3_q2F_vhi_029_cell003.2, root088_m3_q2F_vhi_029_cell004.1, root088_m3_q2F_vhi_029_cell004.2, root088_m3_q2F_vhi_029_cell005.1, root088_m3_q2F_vhi_029_cell005.2, root088_m3_q2F_vhi_029_cell006.1, root088_m3_q2F_vhi_029_cell006.2, root088_m3_q2F_vhi_029_cell007.1, root088_m3_q2F_vhi_029_cell007.2, root088_m3_q2F_vhi_029_cell008.1, root088_m3_q2F_vhi_029_cell008.2, root088_m3_q2F_vhi_029_cell009.1, root088_m3_q2F_vhi_029_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
