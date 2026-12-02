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

/-- Breakpoints of cells 280..289 of piece `vlo` (q = 4). -/
def q4F_vlo_028_b : List QF := [
  (21223, 128000), (8519, 51200), (5343, 32000), (42893, 256000),
  (21521, 128000), (43191, 256000), (2167, 12800), (43489, 256000),
  (21819, 128000), (43787, 256000), (1373, 8000)]

private theorem root088_m3_q4F_vlo_028_cell000 :
    qlt (21223, 128000) (8519, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (21223, 128000) (8519, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell001 :
    qlt (8519, 51200) (5343, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8519, 51200) (5343, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell002 :
    qlt (5343, 32000) (42893, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5343, 32000) (42893, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell003 :
    qlt (42893, 256000) (21521, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (42893, 256000) (21521, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell004 :
    qlt (21521, 128000) (43191, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (21521, 128000) (43191, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell005 :
    qlt (43191, 256000) (2167, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (43191, 256000) (2167, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell006 :
    qlt (2167, 12800) (43489, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2167, 12800) (43489, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell007 :
    qlt (43489, 256000) (21819, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (43489, 256000) (21819, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell008 :
    qlt (21819, 128000) (43787, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (21819, 128000) (43787, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_028_cell009 :
    qlt (43787, 256000) (1373, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (43787, 256000) (1373, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_028 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_028_b = true := by
  simp only [q4F_vlo_028_b, cellsOK, root088_m3_q4F_vlo_028_cell000.1, root088_m3_q4F_vlo_028_cell000.2, root088_m3_q4F_vlo_028_cell001.1, root088_m3_q4F_vlo_028_cell001.2, root088_m3_q4F_vlo_028_cell002.1, root088_m3_q4F_vlo_028_cell002.2, root088_m3_q4F_vlo_028_cell003.1, root088_m3_q4F_vlo_028_cell003.2, root088_m3_q4F_vlo_028_cell004.1, root088_m3_q4F_vlo_028_cell004.2, root088_m3_q4F_vlo_028_cell005.1, root088_m3_q4F_vlo_028_cell005.2, root088_m3_q4F_vlo_028_cell006.1, root088_m3_q4F_vlo_028_cell006.2, root088_m3_q4F_vlo_028_cell007.1, root088_m3_q4F_vlo_028_cell007.2, root088_m3_q4F_vlo_028_cell008.1, root088_m3_q4F_vlo_028_cell008.2, root088_m3_q4F_vlo_028_cell009.1, root088_m3_q4F_vlo_028_cell009.2, Bool.true_and]

/-- Breakpoints of cells 290..299 of piece `vlo` (q = 4). -/
def q4F_vlo_029_b : List QF := [
  (1373, 8000), (8817, 51200), (22117, 128000), (44383, 256000),
  (11133, 64000), (44681, 256000), (4483, 25600), (44979, 256000),
  (5641, 32000), (45277, 256000), (22713, 128000)]

private theorem root088_m3_q4F_vlo_029_cell000 :
    qlt (1373, 8000) (8817, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1373, 8000) (8817, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell001 :
    qlt (8817, 51200) (22117, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8817, 51200) (22117, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell002 :
    qlt (22117, 128000) (44383, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22117, 128000) (44383, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell003 :
    qlt (44383, 256000) (11133, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (44383, 256000) (11133, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell004 :
    qlt (11133, 64000) (44681, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11133, 64000) (44681, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell005 :
    qlt (44681, 256000) (4483, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (44681, 256000) (4483, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell006 :
    qlt (4483, 25600) (44979, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4483, 25600) (44979, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell007 :
    qlt (44979, 256000) (5641, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (44979, 256000) (5641, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell008 :
    qlt (5641, 32000) (45277, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5641, 32000) (45277, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_029_cell009 :
    qlt (45277, 256000) (22713, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (45277, 256000) (22713, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_029 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_029_b = true := by
  simp only [q4F_vlo_029_b, cellsOK, root088_m3_q4F_vlo_029_cell000.1, root088_m3_q4F_vlo_029_cell000.2, root088_m3_q4F_vlo_029_cell001.1, root088_m3_q4F_vlo_029_cell001.2, root088_m3_q4F_vlo_029_cell002.1, root088_m3_q4F_vlo_029_cell002.2, root088_m3_q4F_vlo_029_cell003.1, root088_m3_q4F_vlo_029_cell003.2, root088_m3_q4F_vlo_029_cell004.1, root088_m3_q4F_vlo_029_cell004.2, root088_m3_q4F_vlo_029_cell005.1, root088_m3_q4F_vlo_029_cell005.2, root088_m3_q4F_vlo_029_cell006.1, root088_m3_q4F_vlo_029_cell006.2, root088_m3_q4F_vlo_029_cell007.1, root088_m3_q4F_vlo_029_cell007.2, root088_m3_q4F_vlo_029_cell008.1, root088_m3_q4F_vlo_029_cell008.2, root088_m3_q4F_vlo_029_cell009.1, root088_m3_q4F_vlo_029_cell009.2, Bool.true_and]

/-- Breakpoints of cells 300..309 of piece `vlo` (q = 4). -/
def q4F_vlo_030_b : List QF := [
  (22713, 128000), (1823, 10240), (11431, 64000), (45873, 256000),
  (23011, 128000), (46171, 256000), (579, 3200), (46469, 256000),
  (23309, 128000), (46767, 256000), (11729, 64000)]

private theorem root088_m3_q4F_vlo_030_cell000 :
    qlt (22713, 128000) (1823, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22713, 128000) (1823, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell001 :
    qlt (1823, 10240) (11431, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1823, 10240) (11431, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell002 :
    qlt (11431, 64000) (45873, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11431, 64000) (45873, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell003 :
    qlt (45873, 256000) (23011, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (45873, 256000) (23011, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell004 :
    qlt (23011, 128000) (46171, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23011, 128000) (46171, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell005 :
    qlt (46171, 256000) (579, 3200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (46171, 256000) (579, 3200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell006 :
    qlt (579, 3200) (46469, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (579, 3200) (46469, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell007 :
    qlt (46469, 256000) (23309, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (46469, 256000) (23309, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell008 :
    qlt (23309, 128000) (46767, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23309, 128000) (46767, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_030_cell009 :
    qlt (46767, 256000) (11729, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (46767, 256000) (11729, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_030 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_030_b = true := by
  simp only [q4F_vlo_030_b, cellsOK, root088_m3_q4F_vlo_030_cell000.1, root088_m3_q4F_vlo_030_cell000.2, root088_m3_q4F_vlo_030_cell001.1, root088_m3_q4F_vlo_030_cell001.2, root088_m3_q4F_vlo_030_cell002.1, root088_m3_q4F_vlo_030_cell002.2, root088_m3_q4F_vlo_030_cell003.1, root088_m3_q4F_vlo_030_cell003.2, root088_m3_q4F_vlo_030_cell004.1, root088_m3_q4F_vlo_030_cell004.2, root088_m3_q4F_vlo_030_cell005.1, root088_m3_q4F_vlo_030_cell005.2, root088_m3_q4F_vlo_030_cell006.1, root088_m3_q4F_vlo_030_cell006.2, root088_m3_q4F_vlo_030_cell007.1, root088_m3_q4F_vlo_030_cell007.2, root088_m3_q4F_vlo_030_cell008.1, root088_m3_q4F_vlo_030_cell008.2, root088_m3_q4F_vlo_030_cell009.1, root088_m3_q4F_vlo_030_cell009.2, Bool.true_and]

/-- Breakpoints of cells 310..319 of piece `vlo` (q = 4). -/
def q4F_vlo_031_b : List QF := [
  (11729, 64000), (9413, 51200), (23607, 128000), (47363, 256000),
  (5939, 32000), (4781, 25600), (12027, 64000), (24203, 128000),
  (761, 4000), (24501, 128000), (493, 2560)]

private theorem root088_m3_q4F_vlo_031_cell000 :
    qlt (11729, 64000) (9413, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11729, 64000) (9413, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell001 :
    qlt (9413, 51200) (23607, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9413, 51200) (23607, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell002 :
    qlt (23607, 128000) (47363, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23607, 128000) (47363, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell003 :
    qlt (47363, 256000) (5939, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (47363, 256000) (5939, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell004 :
    qlt (5939, 32000) (4781, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5939, 32000) (4781, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell005 :
    qlt (4781, 25600) (12027, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4781, 25600) (12027, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell006 :
    qlt (12027, 64000) (24203, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12027, 64000) (24203, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell007 :
    qlt (24203, 128000) (761, 4000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24203, 128000) (761, 4000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell008 :
    qlt (761, 4000) (24501, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (761, 4000) (24501, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_031_cell009 :
    qlt (24501, 128000) (493, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24501, 128000) (493, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_031 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_031_b = true := by
  simp only [q4F_vlo_031_b, cellsOK, root088_m3_q4F_vlo_031_cell000.1, root088_m3_q4F_vlo_031_cell000.2, root088_m3_q4F_vlo_031_cell001.1, root088_m3_q4F_vlo_031_cell001.2, root088_m3_q4F_vlo_031_cell002.1, root088_m3_q4F_vlo_031_cell002.2, root088_m3_q4F_vlo_031_cell003.1, root088_m3_q4F_vlo_031_cell003.2, root088_m3_q4F_vlo_031_cell004.1, root088_m3_q4F_vlo_031_cell004.2, root088_m3_q4F_vlo_031_cell005.1, root088_m3_q4F_vlo_031_cell005.2, root088_m3_q4F_vlo_031_cell006.1, root088_m3_q4F_vlo_031_cell006.2, root088_m3_q4F_vlo_031_cell007.1, root088_m3_q4F_vlo_031_cell007.2, root088_m3_q4F_vlo_031_cell008.1, root088_m3_q4F_vlo_031_cell008.2, root088_m3_q4F_vlo_031_cell009.1, root088_m3_q4F_vlo_031_cell009.2, Bool.true_and]

/-- Breakpoints of cells 320..329 of piece `vlo` (q = 4). -/
def q4F_vlo_032_b : List QF := [
  (493, 2560), (24799, 128000), (6237, 32000), (25097, 128000),
  (50343, 256000), (12623, 64000), (50641, 256000), (5079, 25600),
  (50939, 256000), (3193, 16000), (51237, 256000)]

private theorem root088_m3_q4F_vlo_032_cell000 :
    qlt (493, 2560) (24799, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (493, 2560) (24799, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell001 :
    qlt (24799, 128000) (6237, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24799, 128000) (6237, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell002 :
    qlt (6237, 32000) (25097, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6237, 32000) (25097, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell003 :
    qlt (25097, 128000) (50343, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25097, 128000) (50343, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell004 :
    qlt (50343, 256000) (12623, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (50343, 256000) (12623, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell005 :
    qlt (12623, 64000) (50641, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12623, 64000) (50641, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell006 :
    qlt (50641, 256000) (5079, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (50641, 256000) (5079, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell007 :
    qlt (5079, 25600) (50939, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5079, 25600) (50939, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell008 :
    qlt (50939, 256000) (3193, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (50939, 256000) (3193, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_032_cell009 :
    qlt (3193, 16000) (51237, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3193, 16000) (51237, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_032 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_032_b = true := by
  simp only [q4F_vlo_032_b, cellsOK, root088_m3_q4F_vlo_032_cell000.1, root088_m3_q4F_vlo_032_cell000.2, root088_m3_q4F_vlo_032_cell001.1, root088_m3_q4F_vlo_032_cell001.2, root088_m3_q4F_vlo_032_cell002.1, root088_m3_q4F_vlo_032_cell002.2, root088_m3_q4F_vlo_032_cell003.1, root088_m3_q4F_vlo_032_cell003.2, root088_m3_q4F_vlo_032_cell004.1, root088_m3_q4F_vlo_032_cell004.2, root088_m3_q4F_vlo_032_cell005.1, root088_m3_q4F_vlo_032_cell005.2, root088_m3_q4F_vlo_032_cell006.1, root088_m3_q4F_vlo_032_cell006.2, root088_m3_q4F_vlo_032_cell007.1, root088_m3_q4F_vlo_032_cell007.2, root088_m3_q4F_vlo_032_cell008.1, root088_m3_q4F_vlo_032_cell008.2, root088_m3_q4F_vlo_032_cell009.1, root088_m3_q4F_vlo_032_cell009.2, Bool.true_and]

/-- Breakpoints of cells 330..339 of piece `vlo` (q = 4). -/
def q4F_vlo_033_b : List QF := [
  (51237, 256000), (25693, 128000), (10307, 51200), (12921, 64000),
  (25991, 128000), (1307, 6400), (26289, 128000), (13219, 64000),
  (26587, 128000), (1671, 8000), (5377, 25600)]

private theorem root088_m3_q4F_vlo_033_cell000 :
    qlt (51237, 256000) (25693, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (51237, 256000) (25693, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell001 :
    qlt (25693, 128000) (10307, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25693, 128000) (10307, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell002 :
    qlt (10307, 51200) (12921, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10307, 51200) (12921, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell003 :
    qlt (12921, 64000) (25991, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12921, 64000) (25991, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell004 :
    qlt (25991, 128000) (1307, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25991, 128000) (1307, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell005 :
    qlt (1307, 6400) (26289, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1307, 6400) (26289, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell006 :
    qlt (26289, 128000) (13219, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26289, 128000) (13219, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell007 :
    qlt (13219, 64000) (26587, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13219, 64000) (26587, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell008 :
    qlt (26587, 128000) (1671, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26587, 128000) (1671, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_033_cell009 :
    qlt (1671, 8000) (5377, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1671, 8000) (5377, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_033 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_033_b = true := by
  simp only [q4F_vlo_033_b, cellsOK, root088_m3_q4F_vlo_033_cell000.1, root088_m3_q4F_vlo_033_cell000.2, root088_m3_q4F_vlo_033_cell001.1, root088_m3_q4F_vlo_033_cell001.2, root088_m3_q4F_vlo_033_cell002.1, root088_m3_q4F_vlo_033_cell002.2, root088_m3_q4F_vlo_033_cell003.1, root088_m3_q4F_vlo_033_cell003.2, root088_m3_q4F_vlo_033_cell004.1, root088_m3_q4F_vlo_033_cell004.2, root088_m3_q4F_vlo_033_cell005.1, root088_m3_q4F_vlo_033_cell005.2, root088_m3_q4F_vlo_033_cell006.1, root088_m3_q4F_vlo_033_cell006.2, root088_m3_q4F_vlo_033_cell007.1, root088_m3_q4F_vlo_033_cell007.2, root088_m3_q4F_vlo_033_cell008.1, root088_m3_q4F_vlo_033_cell008.2, root088_m3_q4F_vlo_033_cell009.1, root088_m3_q4F_vlo_033_cell009.2, Bool.true_and]

/-- Breakpoints of cells 340..349 of piece `vlo` (q = 4). -/
def q4F_vlo_034_b : List QF := [
  (5377, 25600), (13517, 64000), (27183, 128000), (6833, 32000),
  (27481, 128000), (2763, 12800), (27779, 128000), (3491, 16000),
  (28077, 128000), (14113, 64000), (227, 1024)]

private theorem root088_m3_q4F_vlo_034_cell000 :
    qlt (5377, 25600) (13517, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5377, 25600) (13517, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell001 :
    qlt (13517, 64000) (27183, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13517, 64000) (27183, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell002 :
    qlt (27183, 128000) (6833, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27183, 128000) (6833, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell003 :
    qlt (6833, 32000) (27481, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6833, 32000) (27481, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell004 :
    qlt (27481, 128000) (2763, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27481, 128000) (2763, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell005 :
    qlt (2763, 12800) (27779, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2763, 12800) (27779, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell006 :
    qlt (27779, 128000) (3491, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27779, 128000) (3491, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell007 :
    qlt (3491, 16000) (28077, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3491, 16000) (28077, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell008 :
    qlt (28077, 128000) (14113, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28077, 128000) (14113, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_034_cell009 :
    qlt (14113, 64000) (227, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14113, 64000) (227, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_034 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_034_b = true := by
  simp only [q4F_vlo_034_b, cellsOK, root088_m3_q4F_vlo_034_cell000.1, root088_m3_q4F_vlo_034_cell000.2, root088_m3_q4F_vlo_034_cell001.1, root088_m3_q4F_vlo_034_cell001.2, root088_m3_q4F_vlo_034_cell002.1, root088_m3_q4F_vlo_034_cell002.2, root088_m3_q4F_vlo_034_cell003.1, root088_m3_q4F_vlo_034_cell003.2, root088_m3_q4F_vlo_034_cell004.1, root088_m3_q4F_vlo_034_cell004.2, root088_m3_q4F_vlo_034_cell005.1, root088_m3_q4F_vlo_034_cell005.2, root088_m3_q4F_vlo_034_cell006.1, root088_m3_q4F_vlo_034_cell006.2, root088_m3_q4F_vlo_034_cell007.1, root088_m3_q4F_vlo_034_cell007.2, root088_m3_q4F_vlo_034_cell008.1, root088_m3_q4F_vlo_034_cell008.2, root088_m3_q4F_vlo_034_cell009.1, root088_m3_q4F_vlo_034_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
