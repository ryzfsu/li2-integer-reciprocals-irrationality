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

/-- Breakpoints of cells 0..9 of piece `vhi` (q = 4). -/
def q4F_vhi_000_b : List QF := [
  (3, 5), (769, 1280), (77, 128), (771, 1280),
  (193, 320), (773, 1280), (387, 640), (155, 256),
  (97, 160), (777, 1280), (389, 640)]

private theorem root088_m3_q4F_vhi_000_cell000 :
    qlt (3, 5) (769, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (3, 5) (769, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell001 :
    qlt (769, 1280) (77, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (769, 1280) (77, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell002 :
    qlt (77, 128) (771, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (77, 128) (771, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell003 :
    qlt (771, 1280) (193, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (771, 1280) (193, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell004 :
    qlt (193, 320) (773, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (193, 320) (773, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell005 :
    qlt (773, 1280) (387, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (773, 1280) (387, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell006 :
    qlt (387, 640) (155, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (387, 640) (155, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell007 :
    qlt (155, 256) (97, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (155, 256) (97, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell008 :
    qlt (97, 160) (777, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (97, 160) (777, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_000_cell009 :
    qlt (777, 1280) (389, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (777, 1280) (389, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_000 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_000_b = true := by
  simp only [q4F_vhi_000_b, cellsOK, root088_m3_q4F_vhi_000_cell000.1, root088_m3_q4F_vhi_000_cell000.2, root088_m3_q4F_vhi_000_cell001.1, root088_m3_q4F_vhi_000_cell001.2, root088_m3_q4F_vhi_000_cell002.1, root088_m3_q4F_vhi_000_cell002.2, root088_m3_q4F_vhi_000_cell003.1, root088_m3_q4F_vhi_000_cell003.2, root088_m3_q4F_vhi_000_cell004.1, root088_m3_q4F_vhi_000_cell004.2, root088_m3_q4F_vhi_000_cell005.1, root088_m3_q4F_vhi_000_cell005.2, root088_m3_q4F_vhi_000_cell006.1, root088_m3_q4F_vhi_000_cell006.2, root088_m3_q4F_vhi_000_cell007.1, root088_m3_q4F_vhi_000_cell007.2, root088_m3_q4F_vhi_000_cell008.1, root088_m3_q4F_vhi_000_cell008.2, root088_m3_q4F_vhi_000_cell009.1, root088_m3_q4F_vhi_000_cell009.2, Bool.true_and]

/-- Breakpoints of cells 10..19 of piece `vhi` (q = 4). -/
def q4F_vhi_001_b : List QF := [
  (389, 640), (779, 1280), (39, 64), (781, 1280),
  (391, 640), (783, 1280), (49, 80), (157, 256),
  (393, 640), (787, 1280), (197, 320)]

private theorem root088_m3_q4F_vhi_001_cell000 :
    qlt (389, 640) (779, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (389, 640) (779, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell001 :
    qlt (779, 1280) (39, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (779, 1280) (39, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell002 :
    qlt (39, 64) (781, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (39, 64) (781, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell003 :
    qlt (781, 1280) (391, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (781, 1280) (391, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell004 :
    qlt (391, 640) (783, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (391, 640) (783, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell005 :
    qlt (783, 1280) (49, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (783, 1280) (49, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell006 :
    qlt (49, 80) (157, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (49, 80) (157, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell007 :
    qlt (157, 256) (393, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (157, 256) (393, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell008 :
    qlt (393, 640) (787, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (393, 640) (787, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_001_cell009 :
    qlt (787, 1280) (197, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (787, 1280) (197, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_001 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_001_b = true := by
  simp only [q4F_vhi_001_b, cellsOK, root088_m3_q4F_vhi_001_cell000.1, root088_m3_q4F_vhi_001_cell000.2, root088_m3_q4F_vhi_001_cell001.1, root088_m3_q4F_vhi_001_cell001.2, root088_m3_q4F_vhi_001_cell002.1, root088_m3_q4F_vhi_001_cell002.2, root088_m3_q4F_vhi_001_cell003.1, root088_m3_q4F_vhi_001_cell003.2, root088_m3_q4F_vhi_001_cell004.1, root088_m3_q4F_vhi_001_cell004.2, root088_m3_q4F_vhi_001_cell005.1, root088_m3_q4F_vhi_001_cell005.2, root088_m3_q4F_vhi_001_cell006.1, root088_m3_q4F_vhi_001_cell006.2, root088_m3_q4F_vhi_001_cell007.1, root088_m3_q4F_vhi_001_cell007.2, root088_m3_q4F_vhi_001_cell008.1, root088_m3_q4F_vhi_001_cell008.2, root088_m3_q4F_vhi_001_cell009.1, root088_m3_q4F_vhi_001_cell009.2, Bool.true_and]

/-- Breakpoints of cells 20..29 of piece `vhi` (q = 4). -/
def q4F_vhi_002_b : List QF := [
  (197, 320), (789, 1280), (79, 128), (791, 1280),
  (99, 160), (793, 1280), (397, 640), (159, 256),
  (199, 320), (797, 1280), (399, 640)]

private theorem root088_m3_q4F_vhi_002_cell000 :
    qlt (197, 320) (789, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (197, 320) (789, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell001 :
    qlt (789, 1280) (79, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (789, 1280) (79, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell002 :
    qlt (79, 128) (791, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (79, 128) (791, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell003 :
    qlt (791, 1280) (99, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (791, 1280) (99, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell004 :
    qlt (99, 160) (793, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (99, 160) (793, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell005 :
    qlt (793, 1280) (397, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (793, 1280) (397, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell006 :
    qlt (397, 640) (159, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (397, 640) (159, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell007 :
    qlt (159, 256) (199, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (159, 256) (199, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell008 :
    qlt (199, 320) (797, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (199, 320) (797, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_002_cell009 :
    qlt (797, 1280) (399, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (797, 1280) (399, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_002 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_002_b = true := by
  simp only [q4F_vhi_002_b, cellsOK, root088_m3_q4F_vhi_002_cell000.1, root088_m3_q4F_vhi_002_cell000.2, root088_m3_q4F_vhi_002_cell001.1, root088_m3_q4F_vhi_002_cell001.2, root088_m3_q4F_vhi_002_cell002.1, root088_m3_q4F_vhi_002_cell002.2, root088_m3_q4F_vhi_002_cell003.1, root088_m3_q4F_vhi_002_cell003.2, root088_m3_q4F_vhi_002_cell004.1, root088_m3_q4F_vhi_002_cell004.2, root088_m3_q4F_vhi_002_cell005.1, root088_m3_q4F_vhi_002_cell005.2, root088_m3_q4F_vhi_002_cell006.1, root088_m3_q4F_vhi_002_cell006.2, root088_m3_q4F_vhi_002_cell007.1, root088_m3_q4F_vhi_002_cell007.2, root088_m3_q4F_vhi_002_cell008.1, root088_m3_q4F_vhi_002_cell008.2, root088_m3_q4F_vhi_002_cell009.1, root088_m3_q4F_vhi_002_cell009.2, Bool.true_and]

/-- Breakpoints of cells 30..39 of piece `vhi` (q = 4). -/
def q4F_vhi_003_b : List QF := [
  (399, 640), (799, 1280), (5, 8), (801, 1280),
  (401, 640), (803, 1280), (201, 320), (161, 256),
  (403, 640), (807, 1280), (101, 160)]

private theorem root088_m3_q4F_vhi_003_cell000 :
    qlt (399, 640) (799, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (399, 640) (799, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell001 :
    qlt (799, 1280) (5, 8) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (799, 1280) (5, 8)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell002 :
    qlt (5, 8) (801, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5, 8) (801, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell003 :
    qlt (801, 1280) (401, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (801, 1280) (401, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell004 :
    qlt (401, 640) (803, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (401, 640) (803, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell005 :
    qlt (803, 1280) (201, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (803, 1280) (201, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell006 :
    qlt (201, 320) (161, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (201, 320) (161, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell007 :
    qlt (161, 256) (403, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (161, 256) (403, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell008 :
    qlt (403, 640) (807, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (403, 640) (807, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_003_cell009 :
    qlt (807, 1280) (101, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (807, 1280) (101, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_003 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_003_b = true := by
  simp only [q4F_vhi_003_b, cellsOK, root088_m3_q4F_vhi_003_cell000.1, root088_m3_q4F_vhi_003_cell000.2, root088_m3_q4F_vhi_003_cell001.1, root088_m3_q4F_vhi_003_cell001.2, root088_m3_q4F_vhi_003_cell002.1, root088_m3_q4F_vhi_003_cell002.2, root088_m3_q4F_vhi_003_cell003.1, root088_m3_q4F_vhi_003_cell003.2, root088_m3_q4F_vhi_003_cell004.1, root088_m3_q4F_vhi_003_cell004.2, root088_m3_q4F_vhi_003_cell005.1, root088_m3_q4F_vhi_003_cell005.2, root088_m3_q4F_vhi_003_cell006.1, root088_m3_q4F_vhi_003_cell006.2, root088_m3_q4F_vhi_003_cell007.1, root088_m3_q4F_vhi_003_cell007.2, root088_m3_q4F_vhi_003_cell008.1, root088_m3_q4F_vhi_003_cell008.2, root088_m3_q4F_vhi_003_cell009.1, root088_m3_q4F_vhi_003_cell009.2, Bool.true_and]

/-- Breakpoints of cells 40..49 of piece `vhi` (q = 4). -/
def q4F_vhi_004_b : List QF := [
  (101, 160), (809, 1280), (81, 128), (811, 1280),
  (203, 320), (813, 1280), (407, 640), (163, 256),
  (51, 80), (817, 1280), (409, 640)]

private theorem root088_m3_q4F_vhi_004_cell000 :
    qlt (101, 160) (809, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (101, 160) (809, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell001 :
    qlt (809, 1280) (81, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (809, 1280) (81, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell002 :
    qlt (81, 128) (811, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (81, 128) (811, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell003 :
    qlt (811, 1280) (203, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (811, 1280) (203, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell004 :
    qlt (203, 320) (813, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (203, 320) (813, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell005 :
    qlt (813, 1280) (407, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (813, 1280) (407, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell006 :
    qlt (407, 640) (163, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (407, 640) (163, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell007 :
    qlt (163, 256) (51, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (163, 256) (51, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell008 :
    qlt (51, 80) (817, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (51, 80) (817, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_004_cell009 :
    qlt (817, 1280) (409, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (817, 1280) (409, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_004 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_004_b = true := by
  simp only [q4F_vhi_004_b, cellsOK, root088_m3_q4F_vhi_004_cell000.1, root088_m3_q4F_vhi_004_cell000.2, root088_m3_q4F_vhi_004_cell001.1, root088_m3_q4F_vhi_004_cell001.2, root088_m3_q4F_vhi_004_cell002.1, root088_m3_q4F_vhi_004_cell002.2, root088_m3_q4F_vhi_004_cell003.1, root088_m3_q4F_vhi_004_cell003.2, root088_m3_q4F_vhi_004_cell004.1, root088_m3_q4F_vhi_004_cell004.2, root088_m3_q4F_vhi_004_cell005.1, root088_m3_q4F_vhi_004_cell005.2, root088_m3_q4F_vhi_004_cell006.1, root088_m3_q4F_vhi_004_cell006.2, root088_m3_q4F_vhi_004_cell007.1, root088_m3_q4F_vhi_004_cell007.2, root088_m3_q4F_vhi_004_cell008.1, root088_m3_q4F_vhi_004_cell008.2, root088_m3_q4F_vhi_004_cell009.1, root088_m3_q4F_vhi_004_cell009.2, Bool.true_and]

/-- Breakpoints of cells 50..59 of piece `vhi` (q = 4). -/
def q4F_vhi_005_b : List QF := [
  (409, 640), (819, 1280), (41, 64), (821, 1280),
  (411, 640), (823, 1280), (103, 160), (165, 256),
  (413, 640), (827, 1280), (207, 320)]

private theorem root088_m3_q4F_vhi_005_cell000 :
    qlt (409, 640) (819, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (409, 640) (819, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell001 :
    qlt (819, 1280) (41, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (819, 1280) (41, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell002 :
    qlt (41, 64) (821, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (41, 64) (821, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell003 :
    qlt (821, 1280) (411, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (821, 1280) (411, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell004 :
    qlt (411, 640) (823, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (411, 640) (823, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell005 :
    qlt (823, 1280) (103, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (823, 1280) (103, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell006 :
    qlt (103, 160) (165, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (103, 160) (165, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell007 :
    qlt (165, 256) (413, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (165, 256) (413, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell008 :
    qlt (413, 640) (827, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (413, 640) (827, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_005_cell009 :
    qlt (827, 1280) (207, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (827, 1280) (207, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_005 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_005_b = true := by
  simp only [q4F_vhi_005_b, cellsOK, root088_m3_q4F_vhi_005_cell000.1, root088_m3_q4F_vhi_005_cell000.2, root088_m3_q4F_vhi_005_cell001.1, root088_m3_q4F_vhi_005_cell001.2, root088_m3_q4F_vhi_005_cell002.1, root088_m3_q4F_vhi_005_cell002.2, root088_m3_q4F_vhi_005_cell003.1, root088_m3_q4F_vhi_005_cell003.2, root088_m3_q4F_vhi_005_cell004.1, root088_m3_q4F_vhi_005_cell004.2, root088_m3_q4F_vhi_005_cell005.1, root088_m3_q4F_vhi_005_cell005.2, root088_m3_q4F_vhi_005_cell006.1, root088_m3_q4F_vhi_005_cell006.2, root088_m3_q4F_vhi_005_cell007.1, root088_m3_q4F_vhi_005_cell007.2, root088_m3_q4F_vhi_005_cell008.1, root088_m3_q4F_vhi_005_cell008.2, root088_m3_q4F_vhi_005_cell009.1, root088_m3_q4F_vhi_005_cell009.2, Bool.true_and]

/-- Breakpoints of cells 60..69 of piece `vhi` (q = 4). -/
def q4F_vhi_006_b : List QF := [
  (207, 320), (829, 1280), (83, 128), (831, 1280),
  (13, 20), (833, 1280), (417, 640), (167, 256),
  (209, 320), (837, 1280), (419, 640)]

private theorem root088_m3_q4F_vhi_006_cell000 :
    qlt (207, 320) (829, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (207, 320) (829, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell001 :
    qlt (829, 1280) (83, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (829, 1280) (83, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell002 :
    qlt (83, 128) (831, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (83, 128) (831, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell003 :
    qlt (831, 1280) (13, 20) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (831, 1280) (13, 20)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell004 :
    qlt (13, 20) (833, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (13, 20) (833, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell005 :
    qlt (833, 1280) (417, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (833, 1280) (417, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell006 :
    qlt (417, 640) (167, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (417, 640) (167, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell007 :
    qlt (167, 256) (209, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (167, 256) (209, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell008 :
    qlt (209, 320) (837, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (209, 320) (837, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_006_cell009 :
    qlt (837, 1280) (419, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (837, 1280) (419, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_006 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_006_b = true := by
  simp only [q4F_vhi_006_b, cellsOK, root088_m3_q4F_vhi_006_cell000.1, root088_m3_q4F_vhi_006_cell000.2, root088_m3_q4F_vhi_006_cell001.1, root088_m3_q4F_vhi_006_cell001.2, root088_m3_q4F_vhi_006_cell002.1, root088_m3_q4F_vhi_006_cell002.2, root088_m3_q4F_vhi_006_cell003.1, root088_m3_q4F_vhi_006_cell003.2, root088_m3_q4F_vhi_006_cell004.1, root088_m3_q4F_vhi_006_cell004.2, root088_m3_q4F_vhi_006_cell005.1, root088_m3_q4F_vhi_006_cell005.2, root088_m3_q4F_vhi_006_cell006.1, root088_m3_q4F_vhi_006_cell006.2, root088_m3_q4F_vhi_006_cell007.1, root088_m3_q4F_vhi_006_cell007.2, root088_m3_q4F_vhi_006_cell008.1, root088_m3_q4F_vhi_006_cell008.2, root088_m3_q4F_vhi_006_cell009.1, root088_m3_q4F_vhi_006_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
