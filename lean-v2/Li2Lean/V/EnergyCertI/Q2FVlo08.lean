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

/-- Breakpoints of cells 480..489 of piece `vlo` (q = 2). -/
def q2F_vlo_048_b : List QF := [
  (2201, 6400), (44169, 128000), (22159, 64000), (44467, 128000),
  (5577, 16000), (8953, 25600), (22457, 64000), (45063, 128000),
  (11303, 32000), (45361, 128000), (4551, 12800)]

private theorem root088_m3_q2F_vlo_048_cell000 :
    qlt (2201, 6400) (44169, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2201, 6400) (44169, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell001 :
    qlt (44169, 128000) (22159, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (44169, 128000) (22159, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell002 :
    qlt (22159, 64000) (44467, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22159, 64000) (44467, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell003 :
    qlt (44467, 128000) (5577, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (44467, 128000) (5577, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell004 :
    qlt (5577, 16000) (8953, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5577, 16000) (8953, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell005 :
    qlt (8953, 25600) (22457, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8953, 25600) (22457, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell006 :
    qlt (22457, 64000) (45063, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22457, 64000) (45063, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell007 :
    qlt (45063, 128000) (11303, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (45063, 128000) (11303, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell008 :
    qlt (11303, 32000) (45361, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11303, 32000) (45361, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_048_cell009 :
    qlt (45361, 128000) (4551, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (45361, 128000) (4551, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_048 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_048_b = true := by
  simp only [q2F_vlo_048_b, cellsOK, root088_m3_q2F_vlo_048_cell000.1, root088_m3_q2F_vlo_048_cell000.2, root088_m3_q2F_vlo_048_cell001.1, root088_m3_q2F_vlo_048_cell001.2, root088_m3_q2F_vlo_048_cell002.1, root088_m3_q2F_vlo_048_cell002.2, root088_m3_q2F_vlo_048_cell003.1, root088_m3_q2F_vlo_048_cell003.2, root088_m3_q2F_vlo_048_cell004.1, root088_m3_q2F_vlo_048_cell004.2, root088_m3_q2F_vlo_048_cell005.1, root088_m3_q2F_vlo_048_cell005.2, root088_m3_q2F_vlo_048_cell006.1, root088_m3_q2F_vlo_048_cell006.2, root088_m3_q2F_vlo_048_cell007.1, root088_m3_q2F_vlo_048_cell007.2, root088_m3_q2F_vlo_048_cell008.1, root088_m3_q2F_vlo_048_cell008.2, root088_m3_q2F_vlo_048_cell009.1, root088_m3_q2F_vlo_048_cell009.2, Bool.true_and]

/-- Breakpoints of cells 490..499 of piece `vlo` (q = 2). -/
def q2F_vlo_049_b : List QF := [
  (4551, 12800), (45659, 128000), (2863, 8000), (45957, 128000),
  (23053, 64000), (9251, 25600), (11601, 32000), (46553, 128000),
  (23351, 64000), (46851, 128000), (47, 128)]

private theorem root088_m3_q2F_vlo_049_cell000 :
    qlt (4551, 12800) (45659, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4551, 12800) (45659, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell001 :
    qlt (45659, 128000) (2863, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (45659, 128000) (2863, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell002 :
    qlt (2863, 8000) (45957, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2863, 8000) (45957, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell003 :
    qlt (45957, 128000) (23053, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (45957, 128000) (23053, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell004 :
    qlt (23053, 64000) (9251, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23053, 64000) (9251, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell005 :
    qlt (9251, 25600) (11601, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9251, 25600) (11601, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell006 :
    qlt (11601, 32000) (46553, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11601, 32000) (46553, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell007 :
    qlt (46553, 128000) (23351, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (46553, 128000) (23351, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell008 :
    qlt (23351, 64000) (46851, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23351, 64000) (46851, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_049_cell009 :
    qlt (46851, 128000) (47, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (46851, 128000) (47, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_049 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_049_b = true := by
  simp only [q2F_vlo_049_b, cellsOK, root088_m3_q2F_vlo_049_cell000.1, root088_m3_q2F_vlo_049_cell000.2, root088_m3_q2F_vlo_049_cell001.1, root088_m3_q2F_vlo_049_cell001.2, root088_m3_q2F_vlo_049_cell002.1, root088_m3_q2F_vlo_049_cell002.2, root088_m3_q2F_vlo_049_cell003.1, root088_m3_q2F_vlo_049_cell003.2, root088_m3_q2F_vlo_049_cell004.1, root088_m3_q2F_vlo_049_cell004.2, root088_m3_q2F_vlo_049_cell005.1, root088_m3_q2F_vlo_049_cell005.2, root088_m3_q2F_vlo_049_cell006.1, root088_m3_q2F_vlo_049_cell006.2, root088_m3_q2F_vlo_049_cell007.1, root088_m3_q2F_vlo_049_cell007.2, root088_m3_q2F_vlo_049_cell008.1, root088_m3_q2F_vlo_049_cell008.2, root088_m3_q2F_vlo_049_cell009.1, root088_m3_q2F_vlo_049_cell009.2, Bool.true_and]

/-- Breakpoints of cells 500..509 of piece `vlo` (q = 2). -/
def q2F_vlo_050_b : List QF := [
  (47, 128), (47149, 128000), (23649, 64000), (47447, 128000),
  (11899, 32000), (9549, 25600), (23947, 64000), (48043, 128000),
  (753, 2000), (48341, 128000), (4849, 12800)]

private theorem root088_m3_q2F_vlo_050_cell000 :
    qlt (47, 128) (47149, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (47, 128) (47149, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell001 :
    qlt (47149, 128000) (23649, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (47149, 128000) (23649, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell002 :
    qlt (23649, 64000) (47447, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23649, 64000) (47447, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell003 :
    qlt (47447, 128000) (11899, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (47447, 128000) (11899, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell004 :
    qlt (11899, 32000) (9549, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11899, 32000) (9549, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell005 :
    qlt (9549, 25600) (23947, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9549, 25600) (23947, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell006 :
    qlt (23947, 64000) (48043, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23947, 64000) (48043, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell007 :
    qlt (48043, 128000) (753, 2000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (48043, 128000) (753, 2000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell008 :
    qlt (753, 2000) (48341, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (753, 2000) (48341, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_050_cell009 :
    qlt (48341, 128000) (4849, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (48341, 128000) (4849, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_050 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_050_b = true := by
  simp only [q2F_vlo_050_b, cellsOK, root088_m3_q2F_vlo_050_cell000.1, root088_m3_q2F_vlo_050_cell000.2, root088_m3_q2F_vlo_050_cell001.1, root088_m3_q2F_vlo_050_cell001.2, root088_m3_q2F_vlo_050_cell002.1, root088_m3_q2F_vlo_050_cell002.2, root088_m3_q2F_vlo_050_cell003.1, root088_m3_q2F_vlo_050_cell003.2, root088_m3_q2F_vlo_050_cell004.1, root088_m3_q2F_vlo_050_cell004.2, root088_m3_q2F_vlo_050_cell005.1, root088_m3_q2F_vlo_050_cell005.2, root088_m3_q2F_vlo_050_cell006.1, root088_m3_q2F_vlo_050_cell006.2, root088_m3_q2F_vlo_050_cell007.1, root088_m3_q2F_vlo_050_cell007.2, root088_m3_q2F_vlo_050_cell008.1, root088_m3_q2F_vlo_050_cell008.2, root088_m3_q2F_vlo_050_cell009.1, root088_m3_q2F_vlo_050_cell009.2, Bool.true_and]

/-- Breakpoints of cells 510..519 of piece `vlo` (q = 2). -/
def q2F_vlo_051_b : List QF := [
  (4849, 12800), (48639, 128000), (12197, 32000), (48937, 128000),
  (24543, 64000), (9847, 25600), (6173, 16000), (49533, 128000),
  (24841, 64000), (49831, 128000), (2499, 6400)]

private theorem root088_m3_q2F_vlo_051_cell000 :
    qlt (4849, 12800) (48639, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4849, 12800) (48639, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell001 :
    qlt (48639, 128000) (12197, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (48639, 128000) (12197, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell002 :
    qlt (12197, 32000) (48937, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12197, 32000) (48937, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell003 :
    qlt (48937, 128000) (24543, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (48937, 128000) (24543, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell004 :
    qlt (24543, 64000) (9847, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24543, 64000) (9847, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell005 :
    qlt (9847, 25600) (6173, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9847, 25600) (6173, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell006 :
    qlt (6173, 16000) (49533, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6173, 16000) (49533, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell007 :
    qlt (49533, 128000) (24841, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (49533, 128000) (24841, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell008 :
    qlt (24841, 64000) (49831, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24841, 64000) (49831, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_051_cell009 :
    qlt (49831, 128000) (2499, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (49831, 128000) (2499, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_051 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_051_b = true := by
  simp only [q2F_vlo_051_b, cellsOK, root088_m3_q2F_vlo_051_cell000.1, root088_m3_q2F_vlo_051_cell000.2, root088_m3_q2F_vlo_051_cell001.1, root088_m3_q2F_vlo_051_cell001.2, root088_m3_q2F_vlo_051_cell002.1, root088_m3_q2F_vlo_051_cell002.2, root088_m3_q2F_vlo_051_cell003.1, root088_m3_q2F_vlo_051_cell003.2, root088_m3_q2F_vlo_051_cell004.1, root088_m3_q2F_vlo_051_cell004.2, root088_m3_q2F_vlo_051_cell005.1, root088_m3_q2F_vlo_051_cell005.2, root088_m3_q2F_vlo_051_cell006.1, root088_m3_q2F_vlo_051_cell006.2, root088_m3_q2F_vlo_051_cell007.1, root088_m3_q2F_vlo_051_cell007.2, root088_m3_q2F_vlo_051_cell008.1, root088_m3_q2F_vlo_051_cell008.2, root088_m3_q2F_vlo_051_cell009.1, root088_m3_q2F_vlo_051_cell009.2, Bool.true_and]

/-- Breakpoints of cells 520..529 of piece `vlo` (q = 2). -/
def q2F_vlo_052_b : List QF := [
  (2499, 6400), (50129, 128000), (25139, 64000), (50427, 128000),
  (3161, 8000), (2029, 5120), (25437, 64000), (51023, 128000),
  (12793, 32000), (51321, 128000), (5147, 12800)]

private theorem root088_m3_q2F_vlo_052_cell000 :
    qlt (2499, 6400) (50129, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2499, 6400) (50129, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell001 :
    qlt (50129, 128000) (25139, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (50129, 128000) (25139, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell002 :
    qlt (25139, 64000) (50427, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25139, 64000) (50427, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell003 :
    qlt (50427, 128000) (3161, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (50427, 128000) (3161, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell004 :
    qlt (3161, 8000) (2029, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3161, 8000) (2029, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell005 :
    qlt (2029, 5120) (25437, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2029, 5120) (25437, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell006 :
    qlt (25437, 64000) (51023, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25437, 64000) (51023, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell007 :
    qlt (51023, 128000) (12793, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (51023, 128000) (12793, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell008 :
    qlt (12793, 32000) (51321, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12793, 32000) (51321, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_052_cell009 :
    qlt (51321, 128000) (5147, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (51321, 128000) (5147, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_052 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_052_b = true := by
  simp only [q2F_vlo_052_b, cellsOK, root088_m3_q2F_vlo_052_cell000.1, root088_m3_q2F_vlo_052_cell000.2, root088_m3_q2F_vlo_052_cell001.1, root088_m3_q2F_vlo_052_cell001.2, root088_m3_q2F_vlo_052_cell002.1, root088_m3_q2F_vlo_052_cell002.2, root088_m3_q2F_vlo_052_cell003.1, root088_m3_q2F_vlo_052_cell003.2, root088_m3_q2F_vlo_052_cell004.1, root088_m3_q2F_vlo_052_cell004.2, root088_m3_q2F_vlo_052_cell005.1, root088_m3_q2F_vlo_052_cell005.2, root088_m3_q2F_vlo_052_cell006.1, root088_m3_q2F_vlo_052_cell006.2, root088_m3_q2F_vlo_052_cell007.1, root088_m3_q2F_vlo_052_cell007.2, root088_m3_q2F_vlo_052_cell008.1, root088_m3_q2F_vlo_052_cell008.2, root088_m3_q2F_vlo_052_cell009.1, root088_m3_q2F_vlo_052_cell009.2, Bool.true_and]

/-- Breakpoints of cells 530..539 of piece `vlo` (q = 2). -/
def q2F_vlo_053_b : List QF := [
  (5147, 12800), (51619, 128000), (6471, 16000), (51917, 128000),
  (26033, 64000), (10443, 25600), (13091, 32000), (52513, 128000),
  (26331, 64000), (52811, 128000), (331, 800)]

private theorem root088_m3_q2F_vlo_053_cell000 :
    qlt (5147, 12800) (51619, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5147, 12800) (51619, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell001 :
    qlt (51619, 128000) (6471, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (51619, 128000) (6471, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell002 :
    qlt (6471, 16000) (51917, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6471, 16000) (51917, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell003 :
    qlt (51917, 128000) (26033, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (51917, 128000) (26033, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell004 :
    qlt (26033, 64000) (10443, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26033, 64000) (10443, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell005 :
    qlt (10443, 25600) (13091, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10443, 25600) (13091, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell006 :
    qlt (13091, 32000) (52513, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13091, 32000) (52513, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell007 :
    qlt (52513, 128000) (26331, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (52513, 128000) (26331, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell008 :
    qlt (26331, 64000) (52811, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26331, 64000) (52811, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_053_cell009 :
    qlt (52811, 128000) (331, 800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (52811, 128000) (331, 800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_053 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_053_b = true := by
  simp only [q2F_vlo_053_b, cellsOK, root088_m3_q2F_vlo_053_cell000.1, root088_m3_q2F_vlo_053_cell000.2, root088_m3_q2F_vlo_053_cell001.1, root088_m3_q2F_vlo_053_cell001.2, root088_m3_q2F_vlo_053_cell002.1, root088_m3_q2F_vlo_053_cell002.2, root088_m3_q2F_vlo_053_cell003.1, root088_m3_q2F_vlo_053_cell003.2, root088_m3_q2F_vlo_053_cell004.1, root088_m3_q2F_vlo_053_cell004.2, root088_m3_q2F_vlo_053_cell005.1, root088_m3_q2F_vlo_053_cell005.2, root088_m3_q2F_vlo_053_cell006.1, root088_m3_q2F_vlo_053_cell006.2, root088_m3_q2F_vlo_053_cell007.1, root088_m3_q2F_vlo_053_cell007.2, root088_m3_q2F_vlo_053_cell008.1, root088_m3_q2F_vlo_053_cell008.2, root088_m3_q2F_vlo_053_cell009.1, root088_m3_q2F_vlo_053_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
