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

/-- Breakpoints of cells 420..429 of piece `vlo` (q = 4). -/
def q4F_vlo_042_b : List QF := [
  (7761, 25600), (19477, 64000), (39103, 128000), (9813, 32000),
  (39401, 128000), (791, 2560), (39699, 128000), (4981, 16000),
  (39997, 128000), (20073, 64000), (8059, 25600)]

private theorem root088_m3_q4F_vlo_042_cell000 :
    qlt (7761, 25600) (19477, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7761, 25600) (19477, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell001 :
    qlt (19477, 64000) (39103, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (19477, 64000) (39103, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell002 :
    qlt (39103, 128000) (9813, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39103, 128000) (9813, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell003 :
    qlt (9813, 32000) (39401, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9813, 32000) (39401, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell004 :
    qlt (39401, 128000) (791, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39401, 128000) (791, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell005 :
    qlt (791, 2560) (39699, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (791, 2560) (39699, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell006 :
    qlt (39699, 128000) (4981, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39699, 128000) (4981, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell007 :
    qlt (4981, 16000) (39997, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4981, 16000) (39997, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell008 :
    qlt (39997, 128000) (20073, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39997, 128000) (20073, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_042_cell009 :
    qlt (20073, 64000) (8059, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20073, 64000) (8059, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_042 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_042_b = true := by
  simp only [q4F_vlo_042_b, cellsOK, root088_m3_q4F_vlo_042_cell000.1, root088_m3_q4F_vlo_042_cell000.2, root088_m3_q4F_vlo_042_cell001.1, root088_m3_q4F_vlo_042_cell001.2, root088_m3_q4F_vlo_042_cell002.1, root088_m3_q4F_vlo_042_cell002.2, root088_m3_q4F_vlo_042_cell003.1, root088_m3_q4F_vlo_042_cell003.2, root088_m3_q4F_vlo_042_cell004.1, root088_m3_q4F_vlo_042_cell004.2, root088_m3_q4F_vlo_042_cell005.1, root088_m3_q4F_vlo_042_cell005.2, root088_m3_q4F_vlo_042_cell006.1, root088_m3_q4F_vlo_042_cell006.2, root088_m3_q4F_vlo_042_cell007.1, root088_m3_q4F_vlo_042_cell007.2, root088_m3_q4F_vlo_042_cell008.1, root088_m3_q4F_vlo_042_cell008.2, root088_m3_q4F_vlo_042_cell009.1, root088_m3_q4F_vlo_042_cell009.2, Bool.true_and]

/-- Breakpoints of cells 430..439 of piece `vlo` (q = 4). -/
def q4F_vlo_043_b : List QF := [
  (8059, 25600), (10111, 32000), (40593, 128000), (20371, 64000),
  (40891, 128000), (513, 1600), (41189, 128000), (20669, 64000),
  (41487, 128000), (10409, 32000), (8357, 25600)]

private theorem root088_m3_q4F_vlo_043_cell000 :
    qlt (8059, 25600) (10111, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8059, 25600) (10111, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell001 :
    qlt (10111, 32000) (40593, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10111, 32000) (40593, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell002 :
    qlt (40593, 128000) (20371, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (40593, 128000) (20371, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell003 :
    qlt (20371, 64000) (40891, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20371, 64000) (40891, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell004 :
    qlt (40891, 128000) (513, 1600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (40891, 128000) (513, 1600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell005 :
    qlt (513, 1600) (41189, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (513, 1600) (41189, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell006 :
    qlt (41189, 128000) (20669, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (41189, 128000) (20669, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell007 :
    qlt (20669, 64000) (41487, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20669, 64000) (41487, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell008 :
    qlt (41487, 128000) (10409, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (41487, 128000) (10409, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_043_cell009 :
    qlt (10409, 32000) (8357, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10409, 32000) (8357, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_043 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_043_b = true := by
  simp only [q4F_vlo_043_b, cellsOK, root088_m3_q4F_vlo_043_cell000.1, root088_m3_q4F_vlo_043_cell000.2, root088_m3_q4F_vlo_043_cell001.1, root088_m3_q4F_vlo_043_cell001.2, root088_m3_q4F_vlo_043_cell002.1, root088_m3_q4F_vlo_043_cell002.2, root088_m3_q4F_vlo_043_cell003.1, root088_m3_q4F_vlo_043_cell003.2, root088_m3_q4F_vlo_043_cell004.1, root088_m3_q4F_vlo_043_cell004.2, root088_m3_q4F_vlo_043_cell005.1, root088_m3_q4F_vlo_043_cell005.2, root088_m3_q4F_vlo_043_cell006.1, root088_m3_q4F_vlo_043_cell006.2, root088_m3_q4F_vlo_043_cell007.1, root088_m3_q4F_vlo_043_cell007.2, root088_m3_q4F_vlo_043_cell008.1, root088_m3_q4F_vlo_043_cell008.2, root088_m3_q4F_vlo_043_cell009.1, root088_m3_q4F_vlo_043_cell009.2, Bool.true_and]

/-- Breakpoints of cells 440..449 of piece `vlo` (q = 4). -/
def q4F_vlo_044_b : List QF := [
  (8357, 25600), (20967, 64000), (42083, 128000), (5279, 16000),
  (42381, 128000), (4253, 12800), (42679, 128000), (10707, 32000),
  (42977, 128000), (21563, 64000), (1731, 5120)]

private theorem root088_m3_q4F_vlo_044_cell000 :
    qlt (8357, 25600) (20967, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8357, 25600) (20967, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell001 :
    qlt (20967, 64000) (42083, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20967, 64000) (42083, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell002 :
    qlt (42083, 128000) (5279, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (42083, 128000) (5279, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell003 :
    qlt (5279, 16000) (42381, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5279, 16000) (42381, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell004 :
    qlt (42381, 128000) (4253, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (42381, 128000) (4253, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell005 :
    qlt (4253, 12800) (42679, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4253, 12800) (42679, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell006 :
    qlt (42679, 128000) (10707, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (42679, 128000) (10707, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell007 :
    qlt (10707, 32000) (42977, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10707, 32000) (42977, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell008 :
    qlt (42977, 128000) (21563, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (42977, 128000) (21563, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_044_cell009 :
    qlt (21563, 64000) (1731, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (21563, 64000) (1731, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_044 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_044_b = true := by
  simp only [q4F_vlo_044_b, cellsOK, root088_m3_q4F_vlo_044_cell000.1, root088_m3_q4F_vlo_044_cell000.2, root088_m3_q4F_vlo_044_cell001.1, root088_m3_q4F_vlo_044_cell001.2, root088_m3_q4F_vlo_044_cell002.1, root088_m3_q4F_vlo_044_cell002.2, root088_m3_q4F_vlo_044_cell003.1, root088_m3_q4F_vlo_044_cell003.2, root088_m3_q4F_vlo_044_cell004.1, root088_m3_q4F_vlo_044_cell004.2, root088_m3_q4F_vlo_044_cell005.1, root088_m3_q4F_vlo_044_cell005.2, root088_m3_q4F_vlo_044_cell006.1, root088_m3_q4F_vlo_044_cell006.2, root088_m3_q4F_vlo_044_cell007.1, root088_m3_q4F_vlo_044_cell007.2, root088_m3_q4F_vlo_044_cell008.1, root088_m3_q4F_vlo_044_cell008.2, root088_m3_q4F_vlo_044_cell009.1, root088_m3_q4F_vlo_044_cell009.2, Bool.true_and]

/-- Breakpoints of cells 450..459 of piece `vlo` (q = 4). -/
def q4F_vlo_045_b : List QF := [
  (1731, 5120), (1357, 4000), (43573, 128000), (21861, 64000),
  (43871, 128000), (2201, 6400), (44169, 128000), (22159, 64000),
  (44467, 128000), (5577, 16000), (8953, 25600)]

private theorem root088_m3_q4F_vlo_045_cell000 :
    qlt (1731, 5120) (1357, 4000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1731, 5120) (1357, 4000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell001 :
    qlt (1357, 4000) (43573, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1357, 4000) (43573, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell002 :
    qlt (43573, 128000) (21861, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (43573, 128000) (21861, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell003 :
    qlt (21861, 64000) (43871, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (21861, 64000) (43871, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell004 :
    qlt (43871, 128000) (2201, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (43871, 128000) (2201, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell005 :
    qlt (2201, 6400) (44169, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2201, 6400) (44169, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell006 :
    qlt (44169, 128000) (22159, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (44169, 128000) (22159, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell007 :
    qlt (22159, 64000) (44467, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22159, 64000) (44467, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell008 :
    qlt (44467, 128000) (5577, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (44467, 128000) (5577, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_045_cell009 :
    qlt (5577, 16000) (8953, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5577, 16000) (8953, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_045 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_045_b = true := by
  simp only [q4F_vlo_045_b, cellsOK, root088_m3_q4F_vlo_045_cell000.1, root088_m3_q4F_vlo_045_cell000.2, root088_m3_q4F_vlo_045_cell001.1, root088_m3_q4F_vlo_045_cell001.2, root088_m3_q4F_vlo_045_cell002.1, root088_m3_q4F_vlo_045_cell002.2, root088_m3_q4F_vlo_045_cell003.1, root088_m3_q4F_vlo_045_cell003.2, root088_m3_q4F_vlo_045_cell004.1, root088_m3_q4F_vlo_045_cell004.2, root088_m3_q4F_vlo_045_cell005.1, root088_m3_q4F_vlo_045_cell005.2, root088_m3_q4F_vlo_045_cell006.1, root088_m3_q4F_vlo_045_cell006.2, root088_m3_q4F_vlo_045_cell007.1, root088_m3_q4F_vlo_045_cell007.2, root088_m3_q4F_vlo_045_cell008.1, root088_m3_q4F_vlo_045_cell008.2, root088_m3_q4F_vlo_045_cell009.1, root088_m3_q4F_vlo_045_cell009.2, Bool.true_and]

/-- Breakpoints of cells 460..469 of piece `vlo` (q = 4). -/
def q4F_vlo_046_b : List QF := [
  (8953, 25600), (22457, 64000), (45063, 128000), (11303, 32000),
  (45361, 128000), (4551, 12800), (45659, 128000), (2863, 8000),
  (45957, 128000), (23053, 64000), (9251, 25600)]

private theorem root088_m3_q4F_vlo_046_cell000 :
    qlt (8953, 25600) (22457, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8953, 25600) (22457, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell001 :
    qlt (22457, 64000) (45063, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22457, 64000) (45063, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell002 :
    qlt (45063, 128000) (11303, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (45063, 128000) (11303, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell003 :
    qlt (11303, 32000) (45361, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11303, 32000) (45361, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell004 :
    qlt (45361, 128000) (4551, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (45361, 128000) (4551, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell005 :
    qlt (4551, 12800) (45659, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4551, 12800) (45659, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell006 :
    qlt (45659, 128000) (2863, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (45659, 128000) (2863, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell007 :
    qlt (2863, 8000) (45957, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2863, 8000) (45957, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell008 :
    qlt (45957, 128000) (23053, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (45957, 128000) (23053, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_046_cell009 :
    qlt (23053, 64000) (9251, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23053, 64000) (9251, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_046 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_046_b = true := by
  simp only [q4F_vlo_046_b, cellsOK, root088_m3_q4F_vlo_046_cell000.1, root088_m3_q4F_vlo_046_cell000.2, root088_m3_q4F_vlo_046_cell001.1, root088_m3_q4F_vlo_046_cell001.2, root088_m3_q4F_vlo_046_cell002.1, root088_m3_q4F_vlo_046_cell002.2, root088_m3_q4F_vlo_046_cell003.1, root088_m3_q4F_vlo_046_cell003.2, root088_m3_q4F_vlo_046_cell004.1, root088_m3_q4F_vlo_046_cell004.2, root088_m3_q4F_vlo_046_cell005.1, root088_m3_q4F_vlo_046_cell005.2, root088_m3_q4F_vlo_046_cell006.1, root088_m3_q4F_vlo_046_cell006.2, root088_m3_q4F_vlo_046_cell007.1, root088_m3_q4F_vlo_046_cell007.2, root088_m3_q4F_vlo_046_cell008.1, root088_m3_q4F_vlo_046_cell008.2, root088_m3_q4F_vlo_046_cell009.1, root088_m3_q4F_vlo_046_cell009.2, Bool.true_and]

/-- Breakpoints of cells 470..479 of piece `vlo` (q = 4). -/
def q4F_vlo_047_b : List QF := [
  (9251, 25600), (11601, 32000), (46553, 128000), (23351, 64000),
  (46851, 128000), (47, 128), (47149, 128000), (23649, 64000),
  (47447, 128000), (11899, 32000), (9549, 25600)]

private theorem root088_m3_q4F_vlo_047_cell000 :
    qlt (9251, 25600) (11601, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9251, 25600) (11601, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell001 :
    qlt (11601, 32000) (46553, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11601, 32000) (46553, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell002 :
    qlt (46553, 128000) (23351, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (46553, 128000) (23351, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell003 :
    qlt (23351, 64000) (46851, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23351, 64000) (46851, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell004 :
    qlt (46851, 128000) (47, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (46851, 128000) (47, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell005 :
    qlt (47, 128) (47149, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (47, 128) (47149, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell006 :
    qlt (47149, 128000) (23649, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (47149, 128000) (23649, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell007 :
    qlt (23649, 64000) (47447, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23649, 64000) (47447, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell008 :
    qlt (47447, 128000) (11899, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (47447, 128000) (11899, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_047_cell009 :
    qlt (11899, 32000) (9549, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11899, 32000) (9549, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_047 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_047_b = true := by
  simp only [q4F_vlo_047_b, cellsOK, root088_m3_q4F_vlo_047_cell000.1, root088_m3_q4F_vlo_047_cell000.2, root088_m3_q4F_vlo_047_cell001.1, root088_m3_q4F_vlo_047_cell001.2, root088_m3_q4F_vlo_047_cell002.1, root088_m3_q4F_vlo_047_cell002.2, root088_m3_q4F_vlo_047_cell003.1, root088_m3_q4F_vlo_047_cell003.2, root088_m3_q4F_vlo_047_cell004.1, root088_m3_q4F_vlo_047_cell004.2, root088_m3_q4F_vlo_047_cell005.1, root088_m3_q4F_vlo_047_cell005.2, root088_m3_q4F_vlo_047_cell006.1, root088_m3_q4F_vlo_047_cell006.2, root088_m3_q4F_vlo_047_cell007.1, root088_m3_q4F_vlo_047_cell007.2, root088_m3_q4F_vlo_047_cell008.1, root088_m3_q4F_vlo_047_cell008.2, root088_m3_q4F_vlo_047_cell009.1, root088_m3_q4F_vlo_047_cell009.2, Bool.true_and]

/-- Breakpoints of cells 480..489 of piece `vlo` (q = 4). -/
def q4F_vlo_048_b : List QF := [
  (9549, 25600), (23947, 64000), (48043, 128000), (753, 2000),
  (48341, 128000), (4849, 12800), (48639, 128000), (12197, 32000),
  (48937, 128000), (24543, 64000), (9847, 25600)]

private theorem root088_m3_q4F_vlo_048_cell000 :
    qlt (9549, 25600) (23947, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9549, 25600) (23947, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell001 :
    qlt (23947, 64000) (48043, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23947, 64000) (48043, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell002 :
    qlt (48043, 128000) (753, 2000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (48043, 128000) (753, 2000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell003 :
    qlt (753, 2000) (48341, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (753, 2000) (48341, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell004 :
    qlt (48341, 128000) (4849, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (48341, 128000) (4849, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell005 :
    qlt (4849, 12800) (48639, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4849, 12800) (48639, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell006 :
    qlt (48639, 128000) (12197, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (48639, 128000) (12197, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell007 :
    qlt (12197, 32000) (48937, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12197, 32000) (48937, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell008 :
    qlt (48937, 128000) (24543, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (48937, 128000) (24543, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_048_cell009 :
    qlt (24543, 64000) (9847, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24543, 64000) (9847, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_048 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_048_b = true := by
  simp only [q4F_vlo_048_b, cellsOK, root088_m3_q4F_vlo_048_cell000.1, root088_m3_q4F_vlo_048_cell000.2, root088_m3_q4F_vlo_048_cell001.1, root088_m3_q4F_vlo_048_cell001.2, root088_m3_q4F_vlo_048_cell002.1, root088_m3_q4F_vlo_048_cell002.2, root088_m3_q4F_vlo_048_cell003.1, root088_m3_q4F_vlo_048_cell003.2, root088_m3_q4F_vlo_048_cell004.1, root088_m3_q4F_vlo_048_cell004.2, root088_m3_q4F_vlo_048_cell005.1, root088_m3_q4F_vlo_048_cell005.2, root088_m3_q4F_vlo_048_cell006.1, root088_m3_q4F_vlo_048_cell006.2, root088_m3_q4F_vlo_048_cell007.1, root088_m3_q4F_vlo_048_cell007.2, root088_m3_q4F_vlo_048_cell008.1, root088_m3_q4F_vlo_048_cell008.2, root088_m3_q4F_vlo_048_cell009.1, root088_m3_q4F_vlo_048_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
