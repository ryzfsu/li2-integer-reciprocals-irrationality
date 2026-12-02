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

/-- Breakpoints of cells 210..219 of piece `vhi` (q = 4). -/
def q4F_vhi_021_b : List QF := [
  (489, 640), (979, 1280), (49, 64), (981, 1280),
  (491, 640), (983, 1280), (123, 160), (197, 256),
  (493, 640), (987, 1280), (247, 320)]

private theorem root088_m3_q4F_vhi_021_cell000 :
    qlt (489, 640) (979, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (489, 640) (979, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell001 :
    qlt (979, 1280) (49, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (979, 1280) (49, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell002 :
    qlt (49, 64) (981, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (49, 64) (981, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell003 :
    qlt (981, 1280) (491, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (981, 1280) (491, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell004 :
    qlt (491, 640) (983, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (491, 640) (983, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell005 :
    qlt (983, 1280) (123, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (983, 1280) (123, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell006 :
    qlt (123, 160) (197, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (123, 160) (197, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell007 :
    qlt (197, 256) (493, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (197, 256) (493, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell008 :
    qlt (493, 640) (987, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (493, 640) (987, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_021_cell009 :
    qlt (987, 1280) (247, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (987, 1280) (247, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_021 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_021_b = true := by
  simp only [q4F_vhi_021_b, cellsOK, root088_m3_q4F_vhi_021_cell000.1, root088_m3_q4F_vhi_021_cell000.2, root088_m3_q4F_vhi_021_cell001.1, root088_m3_q4F_vhi_021_cell001.2, root088_m3_q4F_vhi_021_cell002.1, root088_m3_q4F_vhi_021_cell002.2, root088_m3_q4F_vhi_021_cell003.1, root088_m3_q4F_vhi_021_cell003.2, root088_m3_q4F_vhi_021_cell004.1, root088_m3_q4F_vhi_021_cell004.2, root088_m3_q4F_vhi_021_cell005.1, root088_m3_q4F_vhi_021_cell005.2, root088_m3_q4F_vhi_021_cell006.1, root088_m3_q4F_vhi_021_cell006.2, root088_m3_q4F_vhi_021_cell007.1, root088_m3_q4F_vhi_021_cell007.2, root088_m3_q4F_vhi_021_cell008.1, root088_m3_q4F_vhi_021_cell008.2, root088_m3_q4F_vhi_021_cell009.1, root088_m3_q4F_vhi_021_cell009.2, Bool.true_and]

/-- Breakpoints of cells 220..229 of piece `vhi` (q = 4). -/
def q4F_vhi_022_b : List QF := [
  (247, 320), (989, 1280), (99, 128), (991, 1280),
  (31, 40), (993, 1280), (497, 640), (199, 256),
  (249, 320), (997, 1280), (499, 640)]

private theorem root088_m3_q4F_vhi_022_cell000 :
    qlt (247, 320) (989, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (247, 320) (989, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell001 :
    qlt (989, 1280) (99, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (989, 1280) (99, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell002 :
    qlt (99, 128) (991, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (99, 128) (991, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell003 :
    qlt (991, 1280) (31, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (991, 1280) (31, 40)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell004 :
    qlt (31, 40) (993, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (31, 40) (993, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell005 :
    qlt (993, 1280) (497, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (993, 1280) (497, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell006 :
    qlt (497, 640) (199, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (497, 640) (199, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell007 :
    qlt (199, 256) (249, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (199, 256) (249, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell008 :
    qlt (249, 320) (997, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (249, 320) (997, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_022_cell009 :
    qlt (997, 1280) (499, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (997, 1280) (499, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_022 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_022_b = true := by
  simp only [q4F_vhi_022_b, cellsOK, root088_m3_q4F_vhi_022_cell000.1, root088_m3_q4F_vhi_022_cell000.2, root088_m3_q4F_vhi_022_cell001.1, root088_m3_q4F_vhi_022_cell001.2, root088_m3_q4F_vhi_022_cell002.1, root088_m3_q4F_vhi_022_cell002.2, root088_m3_q4F_vhi_022_cell003.1, root088_m3_q4F_vhi_022_cell003.2, root088_m3_q4F_vhi_022_cell004.1, root088_m3_q4F_vhi_022_cell004.2, root088_m3_q4F_vhi_022_cell005.1, root088_m3_q4F_vhi_022_cell005.2, root088_m3_q4F_vhi_022_cell006.1, root088_m3_q4F_vhi_022_cell006.2, root088_m3_q4F_vhi_022_cell007.1, root088_m3_q4F_vhi_022_cell007.2, root088_m3_q4F_vhi_022_cell008.1, root088_m3_q4F_vhi_022_cell008.2, root088_m3_q4F_vhi_022_cell009.1, root088_m3_q4F_vhi_022_cell009.2, Bool.true_and]

/-- Breakpoints of cells 230..239 of piece `vhi` (q = 4). -/
def q4F_vhi_023_b : List QF := [
  (499, 640), (999, 1280), (25, 32), (1001, 1280),
  (501, 640), (1003, 1280), (251, 320), (201, 256),
  (503, 640), (1007, 1280), (63, 80)]

private theorem root088_m3_q4F_vhi_023_cell000 :
    qlt (499, 640) (999, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (499, 640) (999, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell001 :
    qlt (999, 1280) (25, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (999, 1280) (25, 32)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell002 :
    qlt (25, 32) (1001, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (25, 32) (1001, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell003 :
    qlt (1001, 1280) (501, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1001, 1280) (501, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell004 :
    qlt (501, 640) (1003, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (501, 640) (1003, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell005 :
    qlt (1003, 1280) (251, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1003, 1280) (251, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell006 :
    qlt (251, 320) (201, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (251, 320) (201, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell007 :
    qlt (201, 256) (503, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (201, 256) (503, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell008 :
    qlt (503, 640) (1007, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (503, 640) (1007, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_023_cell009 :
    qlt (1007, 1280) (63, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1007, 1280) (63, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_023 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_023_b = true := by
  simp only [q4F_vhi_023_b, cellsOK, root088_m3_q4F_vhi_023_cell000.1, root088_m3_q4F_vhi_023_cell000.2, root088_m3_q4F_vhi_023_cell001.1, root088_m3_q4F_vhi_023_cell001.2, root088_m3_q4F_vhi_023_cell002.1, root088_m3_q4F_vhi_023_cell002.2, root088_m3_q4F_vhi_023_cell003.1, root088_m3_q4F_vhi_023_cell003.2, root088_m3_q4F_vhi_023_cell004.1, root088_m3_q4F_vhi_023_cell004.2, root088_m3_q4F_vhi_023_cell005.1, root088_m3_q4F_vhi_023_cell005.2, root088_m3_q4F_vhi_023_cell006.1, root088_m3_q4F_vhi_023_cell006.2, root088_m3_q4F_vhi_023_cell007.1, root088_m3_q4F_vhi_023_cell007.2, root088_m3_q4F_vhi_023_cell008.1, root088_m3_q4F_vhi_023_cell008.2, root088_m3_q4F_vhi_023_cell009.1, root088_m3_q4F_vhi_023_cell009.2, Bool.true_and]

/-- Breakpoints of cells 240..249 of piece `vhi` (q = 4). -/
def q4F_vhi_024_b : List QF := [
  (63, 80), (1009, 1280), (101, 128), (1011, 1280),
  (253, 320), (1013, 1280), (507, 640), (203, 256),
  (127, 160), (1017, 1280), (509, 640)]

private theorem root088_m3_q4F_vhi_024_cell000 :
    qlt (63, 80) (1009, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (63, 80) (1009, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell001 :
    qlt (1009, 1280) (101, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1009, 1280) (101, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell002 :
    qlt (101, 128) (1011, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (101, 128) (1011, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell003 :
    qlt (1011, 1280) (253, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1011, 1280) (253, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell004 :
    qlt (253, 320) (1013, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (253, 320) (1013, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell005 :
    qlt (1013, 1280) (507, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1013, 1280) (507, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell006 :
    qlt (507, 640) (203, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (507, 640) (203, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell007 :
    qlt (203, 256) (127, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (203, 256) (127, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell008 :
    qlt (127, 160) (1017, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (127, 160) (1017, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_024_cell009 :
    qlt (1017, 1280) (509, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1017, 1280) (509, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_024 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_024_b = true := by
  simp only [q4F_vhi_024_b, cellsOK, root088_m3_q4F_vhi_024_cell000.1, root088_m3_q4F_vhi_024_cell000.2, root088_m3_q4F_vhi_024_cell001.1, root088_m3_q4F_vhi_024_cell001.2, root088_m3_q4F_vhi_024_cell002.1, root088_m3_q4F_vhi_024_cell002.2, root088_m3_q4F_vhi_024_cell003.1, root088_m3_q4F_vhi_024_cell003.2, root088_m3_q4F_vhi_024_cell004.1, root088_m3_q4F_vhi_024_cell004.2, root088_m3_q4F_vhi_024_cell005.1, root088_m3_q4F_vhi_024_cell005.2, root088_m3_q4F_vhi_024_cell006.1, root088_m3_q4F_vhi_024_cell006.2, root088_m3_q4F_vhi_024_cell007.1, root088_m3_q4F_vhi_024_cell007.2, root088_m3_q4F_vhi_024_cell008.1, root088_m3_q4F_vhi_024_cell008.2, root088_m3_q4F_vhi_024_cell009.1, root088_m3_q4F_vhi_024_cell009.2, Bool.true_and]

/-- Breakpoints of cells 250..259 of piece `vhi` (q = 4). -/
def q4F_vhi_025_b : List QF := [
  (509, 640), (1019, 1280), (51, 64), (1021, 1280),
  (511, 640), (1023, 1280), (4, 5), (205, 256),
  (513, 640), (1027, 1280), (257, 320)]

private theorem root088_m3_q4F_vhi_025_cell000 :
    qlt (509, 640) (1019, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (509, 640) (1019, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell001 :
    qlt (1019, 1280) (51, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1019, 1280) (51, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell002 :
    qlt (51, 64) (1021, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (51, 64) (1021, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell003 :
    qlt (1021, 1280) (511, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1021, 1280) (511, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell004 :
    qlt (511, 640) (1023, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (511, 640) (1023, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell005 :
    qlt (1023, 1280) (4, 5) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1023, 1280) (4, 5)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell006 :
    qlt (4, 5) (205, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (4, 5) (205, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell007 :
    qlt (205, 256) (513, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (205, 256) (513, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell008 :
    qlt (513, 640) (1027, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (513, 640) (1027, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_025_cell009 :
    qlt (1027, 1280) (257, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1027, 1280) (257, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_025 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_025_b = true := by
  simp only [q4F_vhi_025_b, cellsOK, root088_m3_q4F_vhi_025_cell000.1, root088_m3_q4F_vhi_025_cell000.2, root088_m3_q4F_vhi_025_cell001.1, root088_m3_q4F_vhi_025_cell001.2, root088_m3_q4F_vhi_025_cell002.1, root088_m3_q4F_vhi_025_cell002.2, root088_m3_q4F_vhi_025_cell003.1, root088_m3_q4F_vhi_025_cell003.2, root088_m3_q4F_vhi_025_cell004.1, root088_m3_q4F_vhi_025_cell004.2, root088_m3_q4F_vhi_025_cell005.1, root088_m3_q4F_vhi_025_cell005.2, root088_m3_q4F_vhi_025_cell006.1, root088_m3_q4F_vhi_025_cell006.2, root088_m3_q4F_vhi_025_cell007.1, root088_m3_q4F_vhi_025_cell007.2, root088_m3_q4F_vhi_025_cell008.1, root088_m3_q4F_vhi_025_cell008.2, root088_m3_q4F_vhi_025_cell009.1, root088_m3_q4F_vhi_025_cell009.2, Bool.true_and]

/-- Breakpoints of cells 260..269 of piece `vhi` (q = 4). -/
def q4F_vhi_026_b : List QF := [
  (257, 320), (1029, 1280), (103, 128), (1031, 1280),
  (129, 160), (1033, 1280), (517, 640), (207, 256),
  (259, 320), (1037, 1280), (519, 640)]

private theorem root088_m3_q4F_vhi_026_cell000 :
    qlt (257, 320) (1029, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (257, 320) (1029, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell001 :
    qlt (1029, 1280) (103, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1029, 1280) (103, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell002 :
    qlt (103, 128) (1031, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (103, 128) (1031, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell003 :
    qlt (1031, 1280) (129, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1031, 1280) (129, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell004 :
    qlt (129, 160) (1033, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (129, 160) (1033, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell005 :
    qlt (1033, 1280) (517, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1033, 1280) (517, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell006 :
    qlt (517, 640) (207, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (517, 640) (207, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell007 :
    qlt (207, 256) (259, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (207, 256) (259, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell008 :
    qlt (259, 320) (1037, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (259, 320) (1037, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_026_cell009 :
    qlt (1037, 1280) (519, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1037, 1280) (519, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_026 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_026_b = true := by
  simp only [q4F_vhi_026_b, cellsOK, root088_m3_q4F_vhi_026_cell000.1, root088_m3_q4F_vhi_026_cell000.2, root088_m3_q4F_vhi_026_cell001.1, root088_m3_q4F_vhi_026_cell001.2, root088_m3_q4F_vhi_026_cell002.1, root088_m3_q4F_vhi_026_cell002.2, root088_m3_q4F_vhi_026_cell003.1, root088_m3_q4F_vhi_026_cell003.2, root088_m3_q4F_vhi_026_cell004.1, root088_m3_q4F_vhi_026_cell004.2, root088_m3_q4F_vhi_026_cell005.1, root088_m3_q4F_vhi_026_cell005.2, root088_m3_q4F_vhi_026_cell006.1, root088_m3_q4F_vhi_026_cell006.2, root088_m3_q4F_vhi_026_cell007.1, root088_m3_q4F_vhi_026_cell007.2, root088_m3_q4F_vhi_026_cell008.1, root088_m3_q4F_vhi_026_cell008.2, root088_m3_q4F_vhi_026_cell009.1, root088_m3_q4F_vhi_026_cell009.2, Bool.true_and]

/-- Breakpoints of cells 270..279 of piece `vhi` (q = 4). -/
def q4F_vhi_027_b : List QF := [
  (519, 640), (1039, 1280), (13, 16), (1041, 1280),
  (521, 640), (1043, 1280), (261, 320), (209, 256),
  (523, 640), (1047, 1280), (131, 160)]

private theorem root088_m3_q4F_vhi_027_cell000 :
    qlt (519, 640) (1039, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (519, 640) (1039, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell001 :
    qlt (1039, 1280) (13, 16) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1039, 1280) (13, 16)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell002 :
    qlt (13, 16) (1041, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (13, 16) (1041, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell003 :
    qlt (1041, 1280) (521, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1041, 1280) (521, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell004 :
    qlt (521, 640) (1043, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (521, 640) (1043, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell005 :
    qlt (1043, 1280) (261, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1043, 1280) (261, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell006 :
    qlt (261, 320) (209, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (261, 320) (209, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell007 :
    qlt (209, 256) (523, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (209, 256) (523, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell008 :
    qlt (523, 640) (1047, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (523, 640) (1047, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_027_cell009 :
    qlt (1047, 1280) (131, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1047, 1280) (131, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_027 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_027_b = true := by
  simp only [q4F_vhi_027_b, cellsOK, root088_m3_q4F_vhi_027_cell000.1, root088_m3_q4F_vhi_027_cell000.2, root088_m3_q4F_vhi_027_cell001.1, root088_m3_q4F_vhi_027_cell001.2, root088_m3_q4F_vhi_027_cell002.1, root088_m3_q4F_vhi_027_cell002.2, root088_m3_q4F_vhi_027_cell003.1, root088_m3_q4F_vhi_027_cell003.2, root088_m3_q4F_vhi_027_cell004.1, root088_m3_q4F_vhi_027_cell004.2, root088_m3_q4F_vhi_027_cell005.1, root088_m3_q4F_vhi_027_cell005.2, root088_m3_q4F_vhi_027_cell006.1, root088_m3_q4F_vhi_027_cell006.2, root088_m3_q4F_vhi_027_cell007.1, root088_m3_q4F_vhi_027_cell007.2, root088_m3_q4F_vhi_027_cell008.1, root088_m3_q4F_vhi_027_cell008.2, root088_m3_q4F_vhi_027_cell009.1, root088_m3_q4F_vhi_027_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
