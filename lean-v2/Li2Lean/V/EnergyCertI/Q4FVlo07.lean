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

/-- Breakpoints of cells 490..499 of piece `vlo` (q = 4). -/
def q4F_vlo_049_b : List QF := [
  (9847, 25600), (6173, 16000), (49533, 128000), (24841, 64000),
  (49831, 128000), (2499, 6400), (50129, 128000), (25139, 64000),
  (50427, 128000), (3161, 8000), (2029, 5120)]

private theorem root088_m3_q4F_vlo_049_cell000 :
    qlt (9847, 25600) (6173, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9847, 25600) (6173, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell001 :
    qlt (6173, 16000) (49533, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6173, 16000) (49533, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell002 :
    qlt (49533, 128000) (24841, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (49533, 128000) (24841, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell003 :
    qlt (24841, 64000) (49831, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24841, 64000) (49831, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell004 :
    qlt (49831, 128000) (2499, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (49831, 128000) (2499, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell005 :
    qlt (2499, 6400) (50129, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2499, 6400) (50129, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell006 :
    qlt (50129, 128000) (25139, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (50129, 128000) (25139, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell007 :
    qlt (25139, 64000) (50427, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25139, 64000) (50427, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell008 :
    qlt (50427, 128000) (3161, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (50427, 128000) (3161, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_049_cell009 :
    qlt (3161, 8000) (2029, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3161, 8000) (2029, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_049 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_049_b = true := by
  simp only [q4F_vlo_049_b, cellsOK, root088_m3_q4F_vlo_049_cell000.1, root088_m3_q4F_vlo_049_cell000.2, root088_m3_q4F_vlo_049_cell001.1, root088_m3_q4F_vlo_049_cell001.2, root088_m3_q4F_vlo_049_cell002.1, root088_m3_q4F_vlo_049_cell002.2, root088_m3_q4F_vlo_049_cell003.1, root088_m3_q4F_vlo_049_cell003.2, root088_m3_q4F_vlo_049_cell004.1, root088_m3_q4F_vlo_049_cell004.2, root088_m3_q4F_vlo_049_cell005.1, root088_m3_q4F_vlo_049_cell005.2, root088_m3_q4F_vlo_049_cell006.1, root088_m3_q4F_vlo_049_cell006.2, root088_m3_q4F_vlo_049_cell007.1, root088_m3_q4F_vlo_049_cell007.2, root088_m3_q4F_vlo_049_cell008.1, root088_m3_q4F_vlo_049_cell008.2, root088_m3_q4F_vlo_049_cell009.1, root088_m3_q4F_vlo_049_cell009.2, Bool.true_and]

/-- Breakpoints of cells 500..509 of piece `vlo` (q = 4). -/
def q4F_vlo_050_b : List QF := [
  (2029, 5120), (25437, 64000), (51023, 128000), (12793, 32000),
  (51321, 128000), (5147, 12800), (51619, 128000), (6471, 16000),
  (51917, 128000), (26033, 64000), (10443, 25600)]

private theorem root088_m3_q4F_vlo_050_cell000 :
    qlt (2029, 5120) (25437, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2029, 5120) (25437, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell001 :
    qlt (25437, 64000) (51023, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25437, 64000) (51023, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell002 :
    qlt (51023, 128000) (12793, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (51023, 128000) (12793, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell003 :
    qlt (12793, 32000) (51321, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12793, 32000) (51321, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell004 :
    qlt (51321, 128000) (5147, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (51321, 128000) (5147, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell005 :
    qlt (5147, 12800) (51619, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5147, 12800) (51619, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell006 :
    qlt (51619, 128000) (6471, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (51619, 128000) (6471, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell007 :
    qlt (6471, 16000) (51917, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6471, 16000) (51917, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell008 :
    qlt (51917, 128000) (26033, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (51917, 128000) (26033, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_050_cell009 :
    qlt (26033, 64000) (10443, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26033, 64000) (10443, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_050 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_050_b = true := by
  simp only [q4F_vlo_050_b, cellsOK, root088_m3_q4F_vlo_050_cell000.1, root088_m3_q4F_vlo_050_cell000.2, root088_m3_q4F_vlo_050_cell001.1, root088_m3_q4F_vlo_050_cell001.2, root088_m3_q4F_vlo_050_cell002.1, root088_m3_q4F_vlo_050_cell002.2, root088_m3_q4F_vlo_050_cell003.1, root088_m3_q4F_vlo_050_cell003.2, root088_m3_q4F_vlo_050_cell004.1, root088_m3_q4F_vlo_050_cell004.2, root088_m3_q4F_vlo_050_cell005.1, root088_m3_q4F_vlo_050_cell005.2, root088_m3_q4F_vlo_050_cell006.1, root088_m3_q4F_vlo_050_cell006.2, root088_m3_q4F_vlo_050_cell007.1, root088_m3_q4F_vlo_050_cell007.2, root088_m3_q4F_vlo_050_cell008.1, root088_m3_q4F_vlo_050_cell008.2, root088_m3_q4F_vlo_050_cell009.1, root088_m3_q4F_vlo_050_cell009.2, Bool.true_and]

/-- Breakpoints of cells 510..519 of piece `vlo` (q = 4). -/
def q4F_vlo_051_b : List QF := [
  (10443, 25600), (13091, 32000), (52513, 128000), (26331, 64000),
  (52811, 128000), (331, 800), (53109, 128000), (26629, 64000),
  (53407, 128000), (13389, 32000), (10741, 25600)]

private theorem root088_m3_q4F_vlo_051_cell000 :
    qlt (10443, 25600) (13091, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10443, 25600) (13091, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell001 :
    qlt (13091, 32000) (52513, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13091, 32000) (52513, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell002 :
    qlt (52513, 128000) (26331, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (52513, 128000) (26331, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell003 :
    qlt (26331, 64000) (52811, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26331, 64000) (52811, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell004 :
    qlt (52811, 128000) (331, 800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (52811, 128000) (331, 800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell005 :
    qlt (331, 800) (53109, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (331, 800) (53109, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell006 :
    qlt (53109, 128000) (26629, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (53109, 128000) (26629, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell007 :
    qlt (26629, 64000) (53407, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26629, 64000) (53407, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell008 :
    qlt (53407, 128000) (13389, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (53407, 128000) (13389, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_051_cell009 :
    qlt (13389, 32000) (10741, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13389, 32000) (10741, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_051 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_051_b = true := by
  simp only [q4F_vlo_051_b, cellsOK, root088_m3_q4F_vlo_051_cell000.1, root088_m3_q4F_vlo_051_cell000.2, root088_m3_q4F_vlo_051_cell001.1, root088_m3_q4F_vlo_051_cell001.2, root088_m3_q4F_vlo_051_cell002.1, root088_m3_q4F_vlo_051_cell002.2, root088_m3_q4F_vlo_051_cell003.1, root088_m3_q4F_vlo_051_cell003.2, root088_m3_q4F_vlo_051_cell004.1, root088_m3_q4F_vlo_051_cell004.2, root088_m3_q4F_vlo_051_cell005.1, root088_m3_q4F_vlo_051_cell005.2, root088_m3_q4F_vlo_051_cell006.1, root088_m3_q4F_vlo_051_cell006.2, root088_m3_q4F_vlo_051_cell007.1, root088_m3_q4F_vlo_051_cell007.2, root088_m3_q4F_vlo_051_cell008.1, root088_m3_q4F_vlo_051_cell008.2, root088_m3_q4F_vlo_051_cell009.1, root088_m3_q4F_vlo_051_cell009.2, Bool.true_and]

/-- Breakpoints of cells 520..529 of piece `vlo` (q = 4). -/
def q4F_vlo_052_b : List QF := [
  (10741, 25600), (26927, 64000), (54003, 128000), (6769, 16000),
  (54301, 128000), (1089, 2560), (54599, 128000), (13687, 32000),
  (54897, 128000), (27523, 64000), (11039, 25600)]

private theorem root088_m3_q4F_vlo_052_cell000 :
    qlt (10741, 25600) (26927, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10741, 25600) (26927, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell001 :
    qlt (26927, 64000) (54003, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26927, 64000) (54003, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell002 :
    qlt (54003, 128000) (6769, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (54003, 128000) (6769, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell003 :
    qlt (6769, 16000) (54301, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6769, 16000) (54301, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell004 :
    qlt (54301, 128000) (1089, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (54301, 128000) (1089, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell005 :
    qlt (1089, 2560) (54599, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1089, 2560) (54599, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell006 :
    qlt (54599, 128000) (13687, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (54599, 128000) (13687, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell007 :
    qlt (13687, 32000) (54897, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13687, 32000) (54897, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell008 :
    qlt (54897, 128000) (27523, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (54897, 128000) (27523, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_052_cell009 :
    qlt (27523, 64000) (11039, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27523, 64000) (11039, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_052 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_052_b = true := by
  simp only [q4F_vlo_052_b, cellsOK, root088_m3_q4F_vlo_052_cell000.1, root088_m3_q4F_vlo_052_cell000.2, root088_m3_q4F_vlo_052_cell001.1, root088_m3_q4F_vlo_052_cell001.2, root088_m3_q4F_vlo_052_cell002.1, root088_m3_q4F_vlo_052_cell002.2, root088_m3_q4F_vlo_052_cell003.1, root088_m3_q4F_vlo_052_cell003.2, root088_m3_q4F_vlo_052_cell004.1, root088_m3_q4F_vlo_052_cell004.2, root088_m3_q4F_vlo_052_cell005.1, root088_m3_q4F_vlo_052_cell005.2, root088_m3_q4F_vlo_052_cell006.1, root088_m3_q4F_vlo_052_cell006.2, root088_m3_q4F_vlo_052_cell007.1, root088_m3_q4F_vlo_052_cell007.2, root088_m3_q4F_vlo_052_cell008.1, root088_m3_q4F_vlo_052_cell008.2, root088_m3_q4F_vlo_052_cell009.1, root088_m3_q4F_vlo_052_cell009.2, Bool.true_and]

/-- Breakpoints of cells 530..539 of piece `vlo` (q = 4). -/
def q4F_vlo_053_b : List QF := [
  (11039, 25600), (3459, 8000), (55493, 128000), (27821, 64000),
  (55791, 128000), (2797, 6400), (56089, 128000), (28119, 64000),
  (56387, 128000), (7067, 16000), (11337, 25600)]

private theorem root088_m3_q4F_vlo_053_cell000 :
    qlt (11039, 25600) (3459, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11039, 25600) (3459, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell001 :
    qlt (3459, 8000) (55493, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3459, 8000) (55493, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell002 :
    qlt (55493, 128000) (27821, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (55493, 128000) (27821, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell003 :
    qlt (27821, 64000) (55791, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27821, 64000) (55791, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell004 :
    qlt (55791, 128000) (2797, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (55791, 128000) (2797, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell005 :
    qlt (2797, 6400) (56089, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2797, 6400) (56089, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell006 :
    qlt (56089, 128000) (28119, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (56089, 128000) (28119, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell007 :
    qlt (28119, 64000) (56387, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28119, 64000) (56387, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell008 :
    qlt (56387, 128000) (7067, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (56387, 128000) (7067, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_053_cell009 :
    qlt (7067, 16000) (11337, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7067, 16000) (11337, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_053 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_053_b = true := by
  simp only [q4F_vlo_053_b, cellsOK, root088_m3_q4F_vlo_053_cell000.1, root088_m3_q4F_vlo_053_cell000.2, root088_m3_q4F_vlo_053_cell001.1, root088_m3_q4F_vlo_053_cell001.2, root088_m3_q4F_vlo_053_cell002.1, root088_m3_q4F_vlo_053_cell002.2, root088_m3_q4F_vlo_053_cell003.1, root088_m3_q4F_vlo_053_cell003.2, root088_m3_q4F_vlo_053_cell004.1, root088_m3_q4F_vlo_053_cell004.2, root088_m3_q4F_vlo_053_cell005.1, root088_m3_q4F_vlo_053_cell005.2, root088_m3_q4F_vlo_053_cell006.1, root088_m3_q4F_vlo_053_cell006.2, root088_m3_q4F_vlo_053_cell007.1, root088_m3_q4F_vlo_053_cell007.2, root088_m3_q4F_vlo_053_cell008.1, root088_m3_q4F_vlo_053_cell008.2, root088_m3_q4F_vlo_053_cell009.1, root088_m3_q4F_vlo_053_cell009.2, Bool.true_and]

/-- Breakpoints of cells 540..549 of piece `vlo` (q = 4). -/
def q4F_vlo_054_b : List QF := [
  (11337, 25600), (28417, 64000), (56983, 128000), (14283, 32000),
  (57281, 128000), (5743, 12800), (57579, 128000), (451, 1000),
  (57877, 128000), (29013, 64000), (2327, 5120)]

private theorem root088_m3_q4F_vlo_054_cell000 :
    qlt (11337, 25600) (28417, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11337, 25600) (28417, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell001 :
    qlt (28417, 64000) (56983, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28417, 64000) (56983, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell002 :
    qlt (56983, 128000) (14283, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (56983, 128000) (14283, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell003 :
    qlt (14283, 32000) (57281, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14283, 32000) (57281, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell004 :
    qlt (57281, 128000) (5743, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (57281, 128000) (5743, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell005 :
    qlt (5743, 12800) (57579, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5743, 12800) (57579, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell006 :
    qlt (57579, 128000) (451, 1000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (57579, 128000) (451, 1000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell007 :
    qlt (451, 1000) (57877, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (451, 1000) (57877, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell008 :
    qlt (57877, 128000) (29013, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (57877, 128000) (29013, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_054_cell009 :
    qlt (29013, 64000) (2327, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29013, 64000) (2327, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_054 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_054_b = true := by
  simp only [q4F_vlo_054_b, cellsOK, root088_m3_q4F_vlo_054_cell000.1, root088_m3_q4F_vlo_054_cell000.2, root088_m3_q4F_vlo_054_cell001.1, root088_m3_q4F_vlo_054_cell001.2, root088_m3_q4F_vlo_054_cell002.1, root088_m3_q4F_vlo_054_cell002.2, root088_m3_q4F_vlo_054_cell003.1, root088_m3_q4F_vlo_054_cell003.2, root088_m3_q4F_vlo_054_cell004.1, root088_m3_q4F_vlo_054_cell004.2, root088_m3_q4F_vlo_054_cell005.1, root088_m3_q4F_vlo_054_cell005.2, root088_m3_q4F_vlo_054_cell006.1, root088_m3_q4F_vlo_054_cell006.2, root088_m3_q4F_vlo_054_cell007.1, root088_m3_q4F_vlo_054_cell007.2, root088_m3_q4F_vlo_054_cell008.1, root088_m3_q4F_vlo_054_cell008.2, root088_m3_q4F_vlo_054_cell009.1, root088_m3_q4F_vlo_054_cell009.2, Bool.true_and]

/-- Breakpoints of cells 550..559 of piece `vlo` (q = 4). -/
def q4F_vlo_055_b : List QF := [
  (2327, 5120), (14581, 32000), (58473, 128000), (29311, 64000),
  (58771, 128000), (1473, 3200), (59069, 128000), (29609, 64000),
  (59367, 128000), (14879, 32000), (11933, 25600)]

private theorem root088_m3_q4F_vlo_055_cell000 :
    qlt (2327, 5120) (14581, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2327, 5120) (14581, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell001 :
    qlt (14581, 32000) (58473, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14581, 32000) (58473, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell002 :
    qlt (58473, 128000) (29311, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (58473, 128000) (29311, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell003 :
    qlt (29311, 64000) (58771, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29311, 64000) (58771, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell004 :
    qlt (58771, 128000) (1473, 3200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (58771, 128000) (1473, 3200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell005 :
    qlt (1473, 3200) (59069, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1473, 3200) (59069, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell006 :
    qlt (59069, 128000) (29609, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (59069, 128000) (29609, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell007 :
    qlt (29609, 64000) (59367, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29609, 64000) (59367, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell008 :
    qlt (59367, 128000) (14879, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (59367, 128000) (14879, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_055_cell009 :
    qlt (14879, 32000) (11933, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14879, 32000) (11933, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_055 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_055_b = true := by
  simp only [q4F_vlo_055_b, cellsOK, root088_m3_q4F_vlo_055_cell000.1, root088_m3_q4F_vlo_055_cell000.2, root088_m3_q4F_vlo_055_cell001.1, root088_m3_q4F_vlo_055_cell001.2, root088_m3_q4F_vlo_055_cell002.1, root088_m3_q4F_vlo_055_cell002.2, root088_m3_q4F_vlo_055_cell003.1, root088_m3_q4F_vlo_055_cell003.2, root088_m3_q4F_vlo_055_cell004.1, root088_m3_q4F_vlo_055_cell004.2, root088_m3_q4F_vlo_055_cell005.1, root088_m3_q4F_vlo_055_cell005.2, root088_m3_q4F_vlo_055_cell006.1, root088_m3_q4F_vlo_055_cell006.2, root088_m3_q4F_vlo_055_cell007.1, root088_m3_q4F_vlo_055_cell007.2, root088_m3_q4F_vlo_055_cell008.1, root088_m3_q4F_vlo_055_cell008.2, root088_m3_q4F_vlo_055_cell009.1, root088_m3_q4F_vlo_055_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
