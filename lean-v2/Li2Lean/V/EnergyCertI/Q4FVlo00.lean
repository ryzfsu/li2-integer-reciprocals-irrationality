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

/-- Breakpoints of cells 0..9 of piece `vlo` (q = 4). -/
def q4F_vlo_000_b : List QF := [
  (1, 250), (81, 12800), (959, 128000), (277, 32000),
  (473, 51200), (1257, 128000), (2663, 256000), (703, 64000),
  (2961, 256000), (311, 25600), (3259, 256000)]

private theorem root088_m3_q4F_vlo_000_cell000 :
    qlt (1, 250) (81, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1, 250) (81, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell001 :
    qlt (81, 12800) (959, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (81, 12800) (959, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell002 :
    qlt (959, 128000) (277, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (959, 128000) (277, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell003 :
    qlt (277, 32000) (473, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (277, 32000) (473, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell004 :
    qlt (473, 51200) (1257, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (473, 51200) (1257, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell005 :
    qlt (1257, 128000) (2663, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1257, 128000) (2663, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell006 :
    qlt (2663, 256000) (703, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2663, 256000) (703, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell007 :
    qlt (703, 64000) (2961, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (703, 64000) (2961, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell008 :
    qlt (2961, 256000) (311, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2961, 256000) (311, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_000_cell009 :
    qlt (311, 25600) (3259, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (311, 25600) (3259, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_000 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_000_b = true := by
  simp only [q4F_vlo_000_b, cellsOK, root088_m3_q4F_vlo_000_cell000.1, root088_m3_q4F_vlo_000_cell000.2, root088_m3_q4F_vlo_000_cell001.1, root088_m3_q4F_vlo_000_cell001.2, root088_m3_q4F_vlo_000_cell002.1, root088_m3_q4F_vlo_000_cell002.2, root088_m3_q4F_vlo_000_cell003.1, root088_m3_q4F_vlo_000_cell003.2, root088_m3_q4F_vlo_000_cell004.1, root088_m3_q4F_vlo_000_cell004.2, root088_m3_q4F_vlo_000_cell005.1, root088_m3_q4F_vlo_000_cell005.2, root088_m3_q4F_vlo_000_cell006.1, root088_m3_q4F_vlo_000_cell006.2, root088_m3_q4F_vlo_000_cell007.1, root088_m3_q4F_vlo_000_cell007.2, root088_m3_q4F_vlo_000_cell008.1, root088_m3_q4F_vlo_000_cell008.2, root088_m3_q4F_vlo_000_cell009.1, root088_m3_q4F_vlo_000_cell009.2, Bool.true_and]

/-- Breakpoints of cells 10..19 of piece `vlo` (q = 4). -/
def q4F_vlo_001_b : List QF := [
  (3259, 256000), (213, 16000), (3557, 256000), (7263, 512000),
  (1853, 128000), (7561, 512000), (771, 51200), (7859, 512000),
  (1001, 64000), (8157, 512000), (4153, 256000)]

private theorem root088_m3_q4F_vlo_001_cell000 :
    qlt (3259, 256000) (213, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3259, 256000) (213, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell001 :
    qlt (213, 16000) (3557, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (213, 16000) (3557, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell002 :
    qlt (3557, 256000) (7263, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3557, 256000) (7263, 512000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell003 :
    qlt (7263, 512000) (1853, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7263, 512000) (1853, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell004 :
    qlt (1853, 128000) (7561, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1853, 128000) (7561, 512000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell005 :
    qlt (7561, 512000) (771, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7561, 512000) (771, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell006 :
    qlt (771, 51200) (7859, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (771, 51200) (7859, 512000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell007 :
    qlt (7859, 512000) (1001, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7859, 512000) (1001, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell008 :
    qlt (1001, 64000) (8157, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1001, 64000) (8157, 512000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_001_cell009 :
    qlt (8157, 512000) (4153, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8157, 512000) (4153, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_001 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_001_b = true := by
  simp only [q4F_vlo_001_b, cellsOK, root088_m3_q4F_vlo_001_cell000.1, root088_m3_q4F_vlo_001_cell000.2, root088_m3_q4F_vlo_001_cell001.1, root088_m3_q4F_vlo_001_cell001.2, root088_m3_q4F_vlo_001_cell002.1, root088_m3_q4F_vlo_001_cell002.2, root088_m3_q4F_vlo_001_cell003.1, root088_m3_q4F_vlo_001_cell003.2, root088_m3_q4F_vlo_001_cell004.1, root088_m3_q4F_vlo_001_cell004.2, root088_m3_q4F_vlo_001_cell005.1, root088_m3_q4F_vlo_001_cell005.2, root088_m3_q4F_vlo_001_cell006.1, root088_m3_q4F_vlo_001_cell006.2, root088_m3_q4F_vlo_001_cell007.1, root088_m3_q4F_vlo_001_cell007.2, root088_m3_q4F_vlo_001_cell008.1, root088_m3_q4F_vlo_001_cell008.2, root088_m3_q4F_vlo_001_cell009.1, root088_m3_q4F_vlo_001_cell009.2, Bool.true_and]

/-- Breakpoints of cells 20..29 of piece `vlo` (q = 4). -/
def q4F_vlo_002_b : List QF := [
  (4153, 256000), (1691, 102400), (2151, 128000), (8753, 512000),
  (4451, 256000), (9051, 512000), (23, 1280), (4749, 256000),
  (2449, 128000), (5047, 256000), (1299, 64000)]

private theorem root088_m3_q4F_vlo_002_cell000 :
    qlt (4153, 256000) (1691, 102400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4153, 256000) (1691, 102400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell001 :
    qlt (1691, 102400) (2151, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1691, 102400) (2151, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell002 :
    qlt (2151, 128000) (8753, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2151, 128000) (8753, 512000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell003 :
    qlt (8753, 512000) (4451, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8753, 512000) (4451, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell004 :
    qlt (4451, 256000) (9051, 512000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4451, 256000) (9051, 512000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell005 :
    qlt (9051, 512000) (23, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9051, 512000) (23, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell006 :
    qlt (23, 1280) (4749, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23, 1280) (4749, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell007 :
    qlt (4749, 256000) (2449, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4749, 256000) (2449, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell008 :
    qlt (2449, 128000) (5047, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2449, 128000) (5047, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_002_cell009 :
    qlt (5047, 256000) (1299, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5047, 256000) (1299, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_002 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_002_b = true := by
  simp only [q4F_vlo_002_b, cellsOK, root088_m3_q4F_vlo_002_cell000.1, root088_m3_q4F_vlo_002_cell000.2, root088_m3_q4F_vlo_002_cell001.1, root088_m3_q4F_vlo_002_cell001.2, root088_m3_q4F_vlo_002_cell002.1, root088_m3_q4F_vlo_002_cell002.2, root088_m3_q4F_vlo_002_cell003.1, root088_m3_q4F_vlo_002_cell003.2, root088_m3_q4F_vlo_002_cell004.1, root088_m3_q4F_vlo_002_cell004.2, root088_m3_q4F_vlo_002_cell005.1, root088_m3_q4F_vlo_002_cell005.2, root088_m3_q4F_vlo_002_cell006.1, root088_m3_q4F_vlo_002_cell006.2, root088_m3_q4F_vlo_002_cell007.1, root088_m3_q4F_vlo_002_cell007.2, root088_m3_q4F_vlo_002_cell008.1, root088_m3_q4F_vlo_002_cell008.2, root088_m3_q4F_vlo_002_cell009.1, root088_m3_q4F_vlo_002_cell009.2, Bool.true_and]

/-- Breakpoints of cells 30..39 of piece `vlo` (q = 4). -/
def q4F_vlo_003_b : List QF := [
  (1299, 64000), (1069, 51200), (2747, 128000), (5643, 256000),
  (181, 8000), (5941, 256000), (609, 25600), (6239, 256000),
  (1597, 64000), (6537, 256000), (3343, 128000)]

private theorem root088_m3_q4F_vlo_003_cell000 :
    qlt (1299, 64000) (1069, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1299, 64000) (1069, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell001 :
    qlt (1069, 51200) (2747, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1069, 51200) (2747, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell002 :
    qlt (2747, 128000) (5643, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2747, 128000) (5643, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell003 :
    qlt (5643, 256000) (181, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5643, 256000) (181, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell004 :
    qlt (181, 8000) (5941, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (181, 8000) (5941, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell005 :
    qlt (5941, 256000) (609, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5941, 256000) (609, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell006 :
    qlt (609, 25600) (6239, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (609, 25600) (6239, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell007 :
    qlt (6239, 256000) (1597, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6239, 256000) (1597, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell008 :
    qlt (1597, 64000) (6537, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1597, 64000) (6537, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_003_cell009 :
    qlt (6537, 256000) (3343, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6537, 256000) (3343, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_003 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_003_b = true := by
  simp only [q4F_vlo_003_b, cellsOK, root088_m3_q4F_vlo_003_cell000.1, root088_m3_q4F_vlo_003_cell000.2, root088_m3_q4F_vlo_003_cell001.1, root088_m3_q4F_vlo_003_cell001.2, root088_m3_q4F_vlo_003_cell002.1, root088_m3_q4F_vlo_003_cell002.2, root088_m3_q4F_vlo_003_cell003.1, root088_m3_q4F_vlo_003_cell003.2, root088_m3_q4F_vlo_003_cell004.1, root088_m3_q4F_vlo_003_cell004.2, root088_m3_q4F_vlo_003_cell005.1, root088_m3_q4F_vlo_003_cell005.2, root088_m3_q4F_vlo_003_cell006.1, root088_m3_q4F_vlo_003_cell006.2, root088_m3_q4F_vlo_003_cell007.1, root088_m3_q4F_vlo_003_cell007.2, root088_m3_q4F_vlo_003_cell008.1, root088_m3_q4F_vlo_003_cell008.2, root088_m3_q4F_vlo_003_cell009.1, root088_m3_q4F_vlo_003_cell009.2, Bool.true_and]

/-- Breakpoints of cells 40..49 of piece `vlo` (q = 4). -/
def q4F_vlo_004_b : List QF := [
  (3343, 128000), (1367, 51200), (873, 32000), (7133, 256000),
  (3641, 128000), (7431, 256000), (379, 12800), (7729, 256000),
  (3939, 128000), (8027, 256000), (511, 16000)]

private theorem root088_m3_q4F_vlo_004_cell000 :
    qlt (3343, 128000) (1367, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3343, 128000) (1367, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell001 :
    qlt (1367, 51200) (873, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1367, 51200) (873, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell002 :
    qlt (873, 32000) (7133, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (873, 32000) (7133, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell003 :
    qlt (7133, 256000) (3641, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7133, 256000) (3641, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell004 :
    qlt (3641, 128000) (7431, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3641, 128000) (7431, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell005 :
    qlt (7431, 256000) (379, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7431, 256000) (379, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell006 :
    qlt (379, 12800) (7729, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (379, 12800) (7729, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell007 :
    qlt (7729, 256000) (3939, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7729, 256000) (3939, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell008 :
    qlt (3939, 128000) (8027, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3939, 128000) (8027, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_004_cell009 :
    qlt (8027, 256000) (511, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8027, 256000) (511, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_004 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_004_b = true := by
  simp only [q4F_vlo_004_b, cellsOK, root088_m3_q4F_vlo_004_cell000.1, root088_m3_q4F_vlo_004_cell000.2, root088_m3_q4F_vlo_004_cell001.1, root088_m3_q4F_vlo_004_cell001.2, root088_m3_q4F_vlo_004_cell002.1, root088_m3_q4F_vlo_004_cell002.2, root088_m3_q4F_vlo_004_cell003.1, root088_m3_q4F_vlo_004_cell003.2, root088_m3_q4F_vlo_004_cell004.1, root088_m3_q4F_vlo_004_cell004.2, root088_m3_q4F_vlo_004_cell005.1, root088_m3_q4F_vlo_004_cell005.2, root088_m3_q4F_vlo_004_cell006.1, root088_m3_q4F_vlo_004_cell006.2, root088_m3_q4F_vlo_004_cell007.1, root088_m3_q4F_vlo_004_cell007.2, root088_m3_q4F_vlo_004_cell008.1, root088_m3_q4F_vlo_004_cell008.2, root088_m3_q4F_vlo_004_cell009.1, root088_m3_q4F_vlo_004_cell009.2, Bool.true_and]

/-- Breakpoints of cells 50..59 of piece `vlo` (q = 4). -/
def q4F_vlo_005_b : List QF := [
  (511, 16000), (333, 10240), (4237, 128000), (8623, 256000),
  (2193, 64000), (8921, 256000), (907, 25600), (9219, 256000),
  (1171, 32000), (9517, 256000), (4833, 128000)]

private theorem root088_m3_q4F_vlo_005_cell000 :
    qlt (511, 16000) (333, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (511, 16000) (333, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell001 :
    qlt (333, 10240) (4237, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (333, 10240) (4237, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell002 :
    qlt (4237, 128000) (8623, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4237, 128000) (8623, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell003 :
    qlt (8623, 256000) (2193, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8623, 256000) (2193, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell004 :
    qlt (2193, 64000) (8921, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2193, 64000) (8921, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell005 :
    qlt (8921, 256000) (907, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8921, 256000) (907, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell006 :
    qlt (907, 25600) (9219, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (907, 25600) (9219, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell007 :
    qlt (9219, 256000) (1171, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9219, 256000) (1171, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell008 :
    qlt (1171, 32000) (9517, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1171, 32000) (9517, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_005_cell009 :
    qlt (9517, 256000) (4833, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9517, 256000) (4833, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_005 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_005_b = true := by
  simp only [q4F_vlo_005_b, cellsOK, root088_m3_q4F_vlo_005_cell000.1, root088_m3_q4F_vlo_005_cell000.2, root088_m3_q4F_vlo_005_cell001.1, root088_m3_q4F_vlo_005_cell001.2, root088_m3_q4F_vlo_005_cell002.1, root088_m3_q4F_vlo_005_cell002.2, root088_m3_q4F_vlo_005_cell003.1, root088_m3_q4F_vlo_005_cell003.2, root088_m3_q4F_vlo_005_cell004.1, root088_m3_q4F_vlo_005_cell004.2, root088_m3_q4F_vlo_005_cell005.1, root088_m3_q4F_vlo_005_cell005.2, root088_m3_q4F_vlo_005_cell006.1, root088_m3_q4F_vlo_005_cell006.2, root088_m3_q4F_vlo_005_cell007.1, root088_m3_q4F_vlo_005_cell007.2, root088_m3_q4F_vlo_005_cell008.1, root088_m3_q4F_vlo_005_cell008.2, root088_m3_q4F_vlo_005_cell009.1, root088_m3_q4F_vlo_005_cell009.2, Bool.true_and]

/-- Breakpoints of cells 60..69 of piece `vlo` (q = 4). -/
def q4F_vlo_006_b : List QF := [
  (4833, 128000), (1963, 51200), (2491, 64000), (10113, 256000),
  (5131, 128000), (10411, 256000), (33, 800), (10709, 256000),
  (5429, 128000), (11007, 256000), (2789, 64000)]

private theorem root088_m3_q4F_vlo_006_cell000 :
    qlt (4833, 128000) (1963, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4833, 128000) (1963, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell001 :
    qlt (1963, 51200) (2491, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1963, 51200) (2491, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell002 :
    qlt (2491, 64000) (10113, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2491, 64000) (10113, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell003 :
    qlt (10113, 256000) (5131, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10113, 256000) (5131, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell004 :
    qlt (5131, 128000) (10411, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5131, 128000) (10411, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell005 :
    qlt (10411, 256000) (33, 800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10411, 256000) (33, 800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell006 :
    qlt (33, 800) (10709, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33, 800) (10709, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell007 :
    qlt (10709, 256000) (5429, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10709, 256000) (5429, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell008 :
    qlt (5429, 128000) (11007, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5429, 128000) (11007, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_006_cell009 :
    qlt (11007, 256000) (2789, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11007, 256000) (2789, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_006 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_006_b = true := by
  simp only [q4F_vlo_006_b, cellsOK, root088_m3_q4F_vlo_006_cell000.1, root088_m3_q4F_vlo_006_cell000.2, root088_m3_q4F_vlo_006_cell001.1, root088_m3_q4F_vlo_006_cell001.2, root088_m3_q4F_vlo_006_cell002.1, root088_m3_q4F_vlo_006_cell002.2, root088_m3_q4F_vlo_006_cell003.1, root088_m3_q4F_vlo_006_cell003.2, root088_m3_q4F_vlo_006_cell004.1, root088_m3_q4F_vlo_006_cell004.2, root088_m3_q4F_vlo_006_cell005.1, root088_m3_q4F_vlo_006_cell005.2, root088_m3_q4F_vlo_006_cell006.1, root088_m3_q4F_vlo_006_cell006.2, root088_m3_q4F_vlo_006_cell007.1, root088_m3_q4F_vlo_006_cell007.2, root088_m3_q4F_vlo_006_cell008.1, root088_m3_q4F_vlo_006_cell008.2, root088_m3_q4F_vlo_006_cell009.1, root088_m3_q4F_vlo_006_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
