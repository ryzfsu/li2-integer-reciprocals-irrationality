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

/-- Breakpoints of cells 300..309 of piece `vlo` (q = 2). -/
def q2F_vlo_030_b : List QF := [
  (4483, 25600), (44979, 256000), (5641, 32000), (45277, 256000),
  (22713, 128000), (1823, 10240), (11431, 64000), (45873, 256000),
  (23011, 128000), (46171, 256000), (579, 3200)]

private theorem root088_m3_q2F_vlo_030_cell000 :
    qlt (4483, 25600) (44979, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4483, 25600) (44979, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell001 :
    qlt (44979, 256000) (5641, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (44979, 256000) (5641, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell002 :
    qlt (5641, 32000) (45277, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5641, 32000) (45277, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell003 :
    qlt (45277, 256000) (22713, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (45277, 256000) (22713, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell004 :
    qlt (22713, 128000) (1823, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22713, 128000) (1823, 10240)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell005 :
    qlt (1823, 10240) (11431, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1823, 10240) (11431, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell006 :
    qlt (11431, 64000) (45873, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11431, 64000) (45873, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell007 :
    qlt (45873, 256000) (23011, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (45873, 256000) (23011, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell008 :
    qlt (23011, 128000) (46171, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23011, 128000) (46171, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_030_cell009 :
    qlt (46171, 256000) (579, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (46171, 256000) (579, 3200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_030 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_030_b = true := by
  simp only [q2F_vlo_030_b, cellsOK, root088_m3_q2F_vlo_030_cell000.1, root088_m3_q2F_vlo_030_cell000.2, root088_m3_q2F_vlo_030_cell001.1, root088_m3_q2F_vlo_030_cell001.2, root088_m3_q2F_vlo_030_cell002.1, root088_m3_q2F_vlo_030_cell002.2, root088_m3_q2F_vlo_030_cell003.1, root088_m3_q2F_vlo_030_cell003.2, root088_m3_q2F_vlo_030_cell004.1, root088_m3_q2F_vlo_030_cell004.2, root088_m3_q2F_vlo_030_cell005.1, root088_m3_q2F_vlo_030_cell005.2, root088_m3_q2F_vlo_030_cell006.1, root088_m3_q2F_vlo_030_cell006.2, root088_m3_q2F_vlo_030_cell007.1, root088_m3_q2F_vlo_030_cell007.2, root088_m3_q2F_vlo_030_cell008.1, root088_m3_q2F_vlo_030_cell008.2, root088_m3_q2F_vlo_030_cell009.1, root088_m3_q2F_vlo_030_cell009.2, Bool.true_and]

/-- Breakpoints of cells 310..319 of piece `vlo` (q = 2). -/
def q2F_vlo_031_b : List QF := [
  (579, 3200), (46469, 256000), (23309, 128000), (46767, 256000),
  (11729, 64000), (9413, 51200), (23607, 128000), (47363, 256000),
  (5939, 32000), (47661, 256000), (4781, 25600)]

private theorem root088_m3_q2F_vlo_031_cell000 :
    qlt (579, 3200) (46469, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (579, 3200) (46469, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell001 :
    qlt (46469, 256000) (23309, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (46469, 256000) (23309, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell002 :
    qlt (23309, 128000) (46767, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23309, 128000) (46767, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell003 :
    qlt (46767, 256000) (11729, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (46767, 256000) (11729, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell004 :
    qlt (11729, 64000) (9413, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11729, 64000) (9413, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell005 :
    qlt (9413, 51200) (23607, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9413, 51200) (23607, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell006 :
    qlt (23607, 128000) (47363, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23607, 128000) (47363, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell007 :
    qlt (47363, 256000) (5939, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (47363, 256000) (5939, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell008 :
    qlt (5939, 32000) (47661, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5939, 32000) (47661, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_031_cell009 :
    qlt (47661, 256000) (4781, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (47661, 256000) (4781, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_031 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_031_b = true := by
  simp only [q2F_vlo_031_b, cellsOK, root088_m3_q2F_vlo_031_cell000.1, root088_m3_q2F_vlo_031_cell000.2, root088_m3_q2F_vlo_031_cell001.1, root088_m3_q2F_vlo_031_cell001.2, root088_m3_q2F_vlo_031_cell002.1, root088_m3_q2F_vlo_031_cell002.2, root088_m3_q2F_vlo_031_cell003.1, root088_m3_q2F_vlo_031_cell003.2, root088_m3_q2F_vlo_031_cell004.1, root088_m3_q2F_vlo_031_cell004.2, root088_m3_q2F_vlo_031_cell005.1, root088_m3_q2F_vlo_031_cell005.2, root088_m3_q2F_vlo_031_cell006.1, root088_m3_q2F_vlo_031_cell006.2, root088_m3_q2F_vlo_031_cell007.1, root088_m3_q2F_vlo_031_cell007.2, root088_m3_q2F_vlo_031_cell008.1, root088_m3_q2F_vlo_031_cell008.2, root088_m3_q2F_vlo_031_cell009.1, root088_m3_q2F_vlo_031_cell009.2, Bool.true_and]

/-- Breakpoints of cells 320..329 of piece `vlo` (q = 2). -/
def q2F_vlo_032_b : List QF := [
  (4781, 25600), (47959, 256000), (12027, 64000), (48257, 256000),
  (24203, 128000), (9711, 51200), (761, 4000), (48853, 256000),
  (24501, 128000), (49151, 256000), (493, 2560)]

private theorem root088_m3_q2F_vlo_032_cell000 :
    qlt (4781, 25600) (47959, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4781, 25600) (47959, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell001 :
    qlt (47959, 256000) (12027, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (47959, 256000) (12027, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell002 :
    qlt (12027, 64000) (48257, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12027, 64000) (48257, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell003 :
    qlt (48257, 256000) (24203, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (48257, 256000) (24203, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell004 :
    qlt (24203, 128000) (9711, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24203, 128000) (9711, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell005 :
    qlt (9711, 51200) (761, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9711, 51200) (761, 4000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell006 :
    qlt (761, 4000) (48853, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (761, 4000) (48853, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell007 :
    qlt (48853, 256000) (24501, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (48853, 256000) (24501, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell008 :
    qlt (24501, 128000) (49151, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24501, 128000) (49151, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_032_cell009 :
    qlt (49151, 256000) (493, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (49151, 256000) (493, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_032 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_032_b = true := by
  simp only [q2F_vlo_032_b, cellsOK, root088_m3_q2F_vlo_032_cell000.1, root088_m3_q2F_vlo_032_cell000.2, root088_m3_q2F_vlo_032_cell001.1, root088_m3_q2F_vlo_032_cell001.2, root088_m3_q2F_vlo_032_cell002.1, root088_m3_q2F_vlo_032_cell002.2, root088_m3_q2F_vlo_032_cell003.1, root088_m3_q2F_vlo_032_cell003.2, root088_m3_q2F_vlo_032_cell004.1, root088_m3_q2F_vlo_032_cell004.2, root088_m3_q2F_vlo_032_cell005.1, root088_m3_q2F_vlo_032_cell005.2, root088_m3_q2F_vlo_032_cell006.1, root088_m3_q2F_vlo_032_cell006.2, root088_m3_q2F_vlo_032_cell007.1, root088_m3_q2F_vlo_032_cell007.2, root088_m3_q2F_vlo_032_cell008.1, root088_m3_q2F_vlo_032_cell008.2, root088_m3_q2F_vlo_032_cell009.1, root088_m3_q2F_vlo_032_cell009.2, Bool.true_and]

/-- Breakpoints of cells 330..339 of piece `vlo` (q = 2). -/
def q2F_vlo_033_b : List QF := [
  (493, 2560), (49449, 256000), (24799, 128000), (49747, 256000),
  (6237, 32000), (10009, 51200), (25097, 128000), (50343, 256000),
  (12623, 64000), (50641, 256000), (5079, 25600)]

private theorem root088_m3_q2F_vlo_033_cell000 :
    qlt (493, 2560) (49449, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (493, 2560) (49449, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell001 :
    qlt (49449, 256000) (24799, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (49449, 256000) (24799, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell002 :
    qlt (24799, 128000) (49747, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24799, 128000) (49747, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell003 :
    qlt (49747, 256000) (6237, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (49747, 256000) (6237, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell004 :
    qlt (6237, 32000) (10009, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6237, 32000) (10009, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell005 :
    qlt (10009, 51200) (25097, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10009, 51200) (25097, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell006 :
    qlt (25097, 128000) (50343, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25097, 128000) (50343, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell007 :
    qlt (50343, 256000) (12623, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (50343, 256000) (12623, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell008 :
    qlt (12623, 64000) (50641, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12623, 64000) (50641, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_033_cell009 :
    qlt (50641, 256000) (5079, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (50641, 256000) (5079, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_033 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_033_b = true := by
  simp only [q2F_vlo_033_b, cellsOK, root088_m3_q2F_vlo_033_cell000.1, root088_m3_q2F_vlo_033_cell000.2, root088_m3_q2F_vlo_033_cell001.1, root088_m3_q2F_vlo_033_cell001.2, root088_m3_q2F_vlo_033_cell002.1, root088_m3_q2F_vlo_033_cell002.2, root088_m3_q2F_vlo_033_cell003.1, root088_m3_q2F_vlo_033_cell003.2, root088_m3_q2F_vlo_033_cell004.1, root088_m3_q2F_vlo_033_cell004.2, root088_m3_q2F_vlo_033_cell005.1, root088_m3_q2F_vlo_033_cell005.2, root088_m3_q2F_vlo_033_cell006.1, root088_m3_q2F_vlo_033_cell006.2, root088_m3_q2F_vlo_033_cell007.1, root088_m3_q2F_vlo_033_cell007.2, root088_m3_q2F_vlo_033_cell008.1, root088_m3_q2F_vlo_033_cell008.2, root088_m3_q2F_vlo_033_cell009.1, root088_m3_q2F_vlo_033_cell009.2, Bool.true_and]

/-- Breakpoints of cells 340..349 of piece `vlo` (q = 2). -/
def q2F_vlo_034_b : List QF := [
  (5079, 25600), (50939, 256000), (3193, 16000), (51237, 256000),
  (25693, 128000), (10307, 51200), (12921, 64000), (51833, 256000),
  (25991, 128000), (52131, 256000), (1307, 6400)]

private theorem root088_m3_q2F_vlo_034_cell000 :
    qlt (5079, 25600) (50939, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5079, 25600) (50939, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell001 :
    qlt (50939, 256000) (3193, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (50939, 256000) (3193, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell002 :
    qlt (3193, 16000) (51237, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3193, 16000) (51237, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell003 :
    qlt (51237, 256000) (25693, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (51237, 256000) (25693, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell004 :
    qlt (25693, 128000) (10307, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25693, 128000) (10307, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell005 :
    qlt (10307, 51200) (12921, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10307, 51200) (12921, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell006 :
    qlt (12921, 64000) (51833, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12921, 64000) (51833, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell007 :
    qlt (51833, 256000) (25991, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (51833, 256000) (25991, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell008 :
    qlt (25991, 128000) (52131, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25991, 128000) (52131, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_034_cell009 :
    qlt (52131, 256000) (1307, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (52131, 256000) (1307, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_034 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_034_b = true := by
  simp only [q2F_vlo_034_b, cellsOK, root088_m3_q2F_vlo_034_cell000.1, root088_m3_q2F_vlo_034_cell000.2, root088_m3_q2F_vlo_034_cell001.1, root088_m3_q2F_vlo_034_cell001.2, root088_m3_q2F_vlo_034_cell002.1, root088_m3_q2F_vlo_034_cell002.2, root088_m3_q2F_vlo_034_cell003.1, root088_m3_q2F_vlo_034_cell003.2, root088_m3_q2F_vlo_034_cell004.1, root088_m3_q2F_vlo_034_cell004.2, root088_m3_q2F_vlo_034_cell005.1, root088_m3_q2F_vlo_034_cell005.2, root088_m3_q2F_vlo_034_cell006.1, root088_m3_q2F_vlo_034_cell006.2, root088_m3_q2F_vlo_034_cell007.1, root088_m3_q2F_vlo_034_cell007.2, root088_m3_q2F_vlo_034_cell008.1, root088_m3_q2F_vlo_034_cell008.2, root088_m3_q2F_vlo_034_cell009.1, root088_m3_q2F_vlo_034_cell009.2, Bool.true_and]

/-- Breakpoints of cells 350..359 of piece `vlo` (q = 2). -/
def q2F_vlo_035_b : List QF := [
  (1307, 6400), (52429, 256000), (26289, 128000), (52727, 256000),
  (13219, 64000), (2121, 10240), (26587, 128000), (53323, 256000),
  (1671, 8000), (53621, 256000), (5377, 25600)]

private theorem root088_m3_q2F_vlo_035_cell000 :
    qlt (1307, 6400) (52429, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1307, 6400) (52429, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell001 :
    qlt (52429, 256000) (26289, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (52429, 256000) (26289, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell002 :
    qlt (26289, 128000) (52727, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26289, 128000) (52727, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell003 :
    qlt (52727, 256000) (13219, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (52727, 256000) (13219, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell004 :
    qlt (13219, 64000) (2121, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13219, 64000) (2121, 10240)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell005 :
    qlt (2121, 10240) (26587, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2121, 10240) (26587, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell006 :
    qlt (26587, 128000) (53323, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26587, 128000) (53323, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell007 :
    qlt (53323, 256000) (1671, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (53323, 256000) (1671, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell008 :
    qlt (1671, 8000) (53621, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1671, 8000) (53621, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_035_cell009 :
    qlt (53621, 256000) (5377, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (53621, 256000) (5377, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_035 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_035_b = true := by
  simp only [q2F_vlo_035_b, cellsOK, root088_m3_q2F_vlo_035_cell000.1, root088_m3_q2F_vlo_035_cell000.2, root088_m3_q2F_vlo_035_cell001.1, root088_m3_q2F_vlo_035_cell001.2, root088_m3_q2F_vlo_035_cell002.1, root088_m3_q2F_vlo_035_cell002.2, root088_m3_q2F_vlo_035_cell003.1, root088_m3_q2F_vlo_035_cell003.2, root088_m3_q2F_vlo_035_cell004.1, root088_m3_q2F_vlo_035_cell004.2, root088_m3_q2F_vlo_035_cell005.1, root088_m3_q2F_vlo_035_cell005.2, root088_m3_q2F_vlo_035_cell006.1, root088_m3_q2F_vlo_035_cell006.2, root088_m3_q2F_vlo_035_cell007.1, root088_m3_q2F_vlo_035_cell007.2, root088_m3_q2F_vlo_035_cell008.1, root088_m3_q2F_vlo_035_cell008.2, root088_m3_q2F_vlo_035_cell009.1, root088_m3_q2F_vlo_035_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
