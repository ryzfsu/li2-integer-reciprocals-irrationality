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

/-- Breakpoints of cells 420..429 of piece `vlo` (q = 2). -/
def q2F_vlo_042_b : List QF := [
  (877, 3200), (35229, 128000), (17689, 64000), (35527, 128000),
  (8919, 32000), (1433, 5120), (17987, 64000), (36123, 128000),
  (2267, 8000), (36421, 128000), (3657, 12800)]

private theorem root088_m3_q2F_vlo_042_cell000 :
    qlt (877, 3200) (35229, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (877, 3200) (35229, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell001 :
    qlt (35229, 128000) (17689, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (35229, 128000) (17689, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell002 :
    qlt (17689, 64000) (35527, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17689, 64000) (35527, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell003 :
    qlt (35527, 128000) (8919, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (35527, 128000) (8919, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell004 :
    qlt (8919, 32000) (1433, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8919, 32000) (1433, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell005 :
    qlt (1433, 5120) (17987, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1433, 5120) (17987, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell006 :
    qlt (17987, 64000) (36123, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17987, 64000) (36123, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell007 :
    qlt (36123, 128000) (2267, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (36123, 128000) (2267, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell008 :
    qlt (2267, 8000) (36421, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2267, 8000) (36421, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_042_cell009 :
    qlt (36421, 128000) (3657, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (36421, 128000) (3657, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_042 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_042_b = true := by
  simp only [q2F_vlo_042_b, cellsOK, root088_m3_q2F_vlo_042_cell000.1, root088_m3_q2F_vlo_042_cell000.2, root088_m3_q2F_vlo_042_cell001.1, root088_m3_q2F_vlo_042_cell001.2, root088_m3_q2F_vlo_042_cell002.1, root088_m3_q2F_vlo_042_cell002.2, root088_m3_q2F_vlo_042_cell003.1, root088_m3_q2F_vlo_042_cell003.2, root088_m3_q2F_vlo_042_cell004.1, root088_m3_q2F_vlo_042_cell004.2, root088_m3_q2F_vlo_042_cell005.1, root088_m3_q2F_vlo_042_cell005.2, root088_m3_q2F_vlo_042_cell006.1, root088_m3_q2F_vlo_042_cell006.2, root088_m3_q2F_vlo_042_cell007.1, root088_m3_q2F_vlo_042_cell007.2, root088_m3_q2F_vlo_042_cell008.1, root088_m3_q2F_vlo_042_cell008.2, root088_m3_q2F_vlo_042_cell009.1, root088_m3_q2F_vlo_042_cell009.2, Bool.true_and]

/-- Breakpoints of cells 430..439 of piece `vlo` (q = 2). -/
def q2F_vlo_043_b : List QF := [
  (3657, 12800), (36719, 128000), (9217, 32000), (37017, 128000),
  (18583, 64000), (7463, 25600), (4683, 16000), (37613, 128000),
  (18881, 64000), (37911, 128000), (1903, 6400)]

private theorem root088_m3_q2F_vlo_043_cell000 :
    qlt (3657, 12800) (36719, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3657, 12800) (36719, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell001 :
    qlt (36719, 128000) (9217, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (36719, 128000) (9217, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell002 :
    qlt (9217, 32000) (37017, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9217, 32000) (37017, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell003 :
    qlt (37017, 128000) (18583, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (37017, 128000) (18583, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell004 :
    qlt (18583, 64000) (7463, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18583, 64000) (7463, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell005 :
    qlt (7463, 25600) (4683, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7463, 25600) (4683, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell006 :
    qlt (4683, 16000) (37613, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4683, 16000) (37613, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell007 :
    qlt (37613, 128000) (18881, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (37613, 128000) (18881, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell008 :
    qlt (18881, 64000) (37911, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18881, 64000) (37911, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_043_cell009 :
    qlt (37911, 128000) (1903, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (37911, 128000) (1903, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_043 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_043_b = true := by
  simp only [q2F_vlo_043_b, cellsOK, root088_m3_q2F_vlo_043_cell000.1, root088_m3_q2F_vlo_043_cell000.2, root088_m3_q2F_vlo_043_cell001.1, root088_m3_q2F_vlo_043_cell001.2, root088_m3_q2F_vlo_043_cell002.1, root088_m3_q2F_vlo_043_cell002.2, root088_m3_q2F_vlo_043_cell003.1, root088_m3_q2F_vlo_043_cell003.2, root088_m3_q2F_vlo_043_cell004.1, root088_m3_q2F_vlo_043_cell004.2, root088_m3_q2F_vlo_043_cell005.1, root088_m3_q2F_vlo_043_cell005.2, root088_m3_q2F_vlo_043_cell006.1, root088_m3_q2F_vlo_043_cell006.2, root088_m3_q2F_vlo_043_cell007.1, root088_m3_q2F_vlo_043_cell007.2, root088_m3_q2F_vlo_043_cell008.1, root088_m3_q2F_vlo_043_cell008.2, root088_m3_q2F_vlo_043_cell009.1, root088_m3_q2F_vlo_043_cell009.2, Bool.true_and]

/-- Breakpoints of cells 440..449 of piece `vlo` (q = 2). -/
def q2F_vlo_044_b : List QF := [
  (1903, 6400), (38209, 128000), (19179, 64000), (38507, 128000),
  (151, 500), (7761, 25600), (19477, 64000), (39103, 128000),
  (9813, 32000), (39401, 128000), (791, 2560)]

private theorem root088_m3_q2F_vlo_044_cell000 :
    qlt (1903, 6400) (38209, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1903, 6400) (38209, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell001 :
    qlt (38209, 128000) (19179, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (38209, 128000) (19179, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell002 :
    qlt (19179, 64000) (38507, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19179, 64000) (38507, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell003 :
    qlt (38507, 128000) (151, 500) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (38507, 128000) (151, 500)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell004 :
    qlt (151, 500) (7761, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (151, 500) (7761, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell005 :
    qlt (7761, 25600) (19477, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7761, 25600) (19477, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell006 :
    qlt (19477, 64000) (39103, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19477, 64000) (39103, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell007 :
    qlt (39103, 128000) (9813, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39103, 128000) (9813, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell008 :
    qlt (9813, 32000) (39401, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9813, 32000) (39401, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_044_cell009 :
    qlt (39401, 128000) (791, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39401, 128000) (791, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_044 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_044_b = true := by
  simp only [q2F_vlo_044_b, cellsOK, root088_m3_q2F_vlo_044_cell000.1, root088_m3_q2F_vlo_044_cell000.2, root088_m3_q2F_vlo_044_cell001.1, root088_m3_q2F_vlo_044_cell001.2, root088_m3_q2F_vlo_044_cell002.1, root088_m3_q2F_vlo_044_cell002.2, root088_m3_q2F_vlo_044_cell003.1, root088_m3_q2F_vlo_044_cell003.2, root088_m3_q2F_vlo_044_cell004.1, root088_m3_q2F_vlo_044_cell004.2, root088_m3_q2F_vlo_044_cell005.1, root088_m3_q2F_vlo_044_cell005.2, root088_m3_q2F_vlo_044_cell006.1, root088_m3_q2F_vlo_044_cell006.2, root088_m3_q2F_vlo_044_cell007.1, root088_m3_q2F_vlo_044_cell007.2, root088_m3_q2F_vlo_044_cell008.1, root088_m3_q2F_vlo_044_cell008.2, root088_m3_q2F_vlo_044_cell009.1, root088_m3_q2F_vlo_044_cell009.2, Bool.true_and]

/-- Breakpoints of cells 450..459 of piece `vlo` (q = 2). -/
def q2F_vlo_045_b : List QF := [
  (791, 2560), (39699, 128000), (4981, 16000), (39997, 128000),
  (20073, 64000), (8059, 25600), (10111, 32000), (40593, 128000),
  (20371, 64000), (40891, 128000), (513, 1600)]

private theorem root088_m3_q2F_vlo_045_cell000 :
    qlt (791, 2560) (39699, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (791, 2560) (39699, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell001 :
    qlt (39699, 128000) (4981, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39699, 128000) (4981, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell002 :
    qlt (4981, 16000) (39997, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4981, 16000) (39997, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell003 :
    qlt (39997, 128000) (20073, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39997, 128000) (20073, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell004 :
    qlt (20073, 64000) (8059, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20073, 64000) (8059, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell005 :
    qlt (8059, 25600) (10111, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8059, 25600) (10111, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell006 :
    qlt (10111, 32000) (40593, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10111, 32000) (40593, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell007 :
    qlt (40593, 128000) (20371, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (40593, 128000) (20371, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell008 :
    qlt (20371, 64000) (40891, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20371, 64000) (40891, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_045_cell009 :
    qlt (40891, 128000) (513, 1600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (40891, 128000) (513, 1600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_045 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_045_b = true := by
  simp only [q2F_vlo_045_b, cellsOK, root088_m3_q2F_vlo_045_cell000.1, root088_m3_q2F_vlo_045_cell000.2, root088_m3_q2F_vlo_045_cell001.1, root088_m3_q2F_vlo_045_cell001.2, root088_m3_q2F_vlo_045_cell002.1, root088_m3_q2F_vlo_045_cell002.2, root088_m3_q2F_vlo_045_cell003.1, root088_m3_q2F_vlo_045_cell003.2, root088_m3_q2F_vlo_045_cell004.1, root088_m3_q2F_vlo_045_cell004.2, root088_m3_q2F_vlo_045_cell005.1, root088_m3_q2F_vlo_045_cell005.2, root088_m3_q2F_vlo_045_cell006.1, root088_m3_q2F_vlo_045_cell006.2, root088_m3_q2F_vlo_045_cell007.1, root088_m3_q2F_vlo_045_cell007.2, root088_m3_q2F_vlo_045_cell008.1, root088_m3_q2F_vlo_045_cell008.2, root088_m3_q2F_vlo_045_cell009.1, root088_m3_q2F_vlo_045_cell009.2, Bool.true_and]

/-- Breakpoints of cells 460..469 of piece `vlo` (q = 2). -/
def q2F_vlo_046_b : List QF := [
  (513, 1600), (41189, 128000), (20669, 64000), (41487, 128000),
  (10409, 32000), (8357, 25600), (20967, 64000), (42083, 128000),
  (5279, 16000), (42381, 128000), (4253, 12800)]

private theorem root088_m3_q2F_vlo_046_cell000 :
    qlt (513, 1600) (41189, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (513, 1600) (41189, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell001 :
    qlt (41189, 128000) (20669, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (41189, 128000) (20669, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell002 :
    qlt (20669, 64000) (41487, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20669, 64000) (41487, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell003 :
    qlt (41487, 128000) (10409, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (41487, 128000) (10409, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell004 :
    qlt (10409, 32000) (8357, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10409, 32000) (8357, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell005 :
    qlt (8357, 25600) (20967, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8357, 25600) (20967, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell006 :
    qlt (20967, 64000) (42083, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20967, 64000) (42083, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell007 :
    qlt (42083, 128000) (5279, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (42083, 128000) (5279, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell008 :
    qlt (5279, 16000) (42381, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5279, 16000) (42381, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_046_cell009 :
    qlt (42381, 128000) (4253, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (42381, 128000) (4253, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_046 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_046_b = true := by
  simp only [q2F_vlo_046_b, cellsOK, root088_m3_q2F_vlo_046_cell000.1, root088_m3_q2F_vlo_046_cell000.2, root088_m3_q2F_vlo_046_cell001.1, root088_m3_q2F_vlo_046_cell001.2, root088_m3_q2F_vlo_046_cell002.1, root088_m3_q2F_vlo_046_cell002.2, root088_m3_q2F_vlo_046_cell003.1, root088_m3_q2F_vlo_046_cell003.2, root088_m3_q2F_vlo_046_cell004.1, root088_m3_q2F_vlo_046_cell004.2, root088_m3_q2F_vlo_046_cell005.1, root088_m3_q2F_vlo_046_cell005.2, root088_m3_q2F_vlo_046_cell006.1, root088_m3_q2F_vlo_046_cell006.2, root088_m3_q2F_vlo_046_cell007.1, root088_m3_q2F_vlo_046_cell007.2, root088_m3_q2F_vlo_046_cell008.1, root088_m3_q2F_vlo_046_cell008.2, root088_m3_q2F_vlo_046_cell009.1, root088_m3_q2F_vlo_046_cell009.2, Bool.true_and]

/-- Breakpoints of cells 470..479 of piece `vlo` (q = 2). -/
def q2F_vlo_047_b : List QF := [
  (4253, 12800), (42679, 128000), (10707, 32000), (42977, 128000),
  (21563, 64000), (1731, 5120), (1357, 4000), (43573, 128000),
  (21861, 64000), (43871, 128000), (2201, 6400)]

private theorem root088_m3_q2F_vlo_047_cell000 :
    qlt (4253, 12800) (42679, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4253, 12800) (42679, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell001 :
    qlt (42679, 128000) (10707, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (42679, 128000) (10707, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell002 :
    qlt (10707, 32000) (42977, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10707, 32000) (42977, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell003 :
    qlt (42977, 128000) (21563, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (42977, 128000) (21563, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell004 :
    qlt (21563, 64000) (1731, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21563, 64000) (1731, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell005 :
    qlt (1731, 5120) (1357, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1731, 5120) (1357, 4000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell006 :
    qlt (1357, 4000) (43573, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1357, 4000) (43573, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell007 :
    qlt (43573, 128000) (21861, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (43573, 128000) (21861, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell008 :
    qlt (21861, 64000) (43871, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21861, 64000) (43871, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_047_cell009 :
    qlt (43871, 128000) (2201, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (43871, 128000) (2201, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_047 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_047_b = true := by
  simp only [q2F_vlo_047_b, cellsOK, root088_m3_q2F_vlo_047_cell000.1, root088_m3_q2F_vlo_047_cell000.2, root088_m3_q2F_vlo_047_cell001.1, root088_m3_q2F_vlo_047_cell001.2, root088_m3_q2F_vlo_047_cell002.1, root088_m3_q2F_vlo_047_cell002.2, root088_m3_q2F_vlo_047_cell003.1, root088_m3_q2F_vlo_047_cell003.2, root088_m3_q2F_vlo_047_cell004.1, root088_m3_q2F_vlo_047_cell004.2, root088_m3_q2F_vlo_047_cell005.1, root088_m3_q2F_vlo_047_cell005.2, root088_m3_q2F_vlo_047_cell006.1, root088_m3_q2F_vlo_047_cell006.2, root088_m3_q2F_vlo_047_cell007.1, root088_m3_q2F_vlo_047_cell007.2, root088_m3_q2F_vlo_047_cell008.1, root088_m3_q2F_vlo_047_cell008.2, root088_m3_q2F_vlo_047_cell009.1, root088_m3_q2F_vlo_047_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
