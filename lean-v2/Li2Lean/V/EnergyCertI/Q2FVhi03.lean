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

/-- Breakpoints of cells 180..189 of piece `vhi` (q = 2). -/
def q2F_vhi_018_b : List QF := [
  (237, 320), (949, 1280), (95, 128), (951, 1280),
  (119, 160), (953, 1280), (477, 640), (191, 256),
  (239, 320), (957, 1280), (479, 640)]

private theorem root088_m3_q2F_vhi_018_cell000 :
    qlt (237, 320) (949, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (237, 320) (949, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell001 :
    qlt (949, 1280) (95, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (949, 1280) (95, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell002 :
    qlt (95, 128) (951, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (95, 128) (951, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell003 :
    qlt (951, 1280) (119, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (951, 1280) (119, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell004 :
    qlt (119, 160) (953, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (119, 160) (953, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell005 :
    qlt (953, 1280) (477, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (953, 1280) (477, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell006 :
    qlt (477, 640) (191, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (477, 640) (191, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell007 :
    qlt (191, 256) (239, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (191, 256) (239, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell008 :
    qlt (239, 320) (957, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (239, 320) (957, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_018_cell009 :
    qlt (957, 1280) (479, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (957, 1280) (479, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_018 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_018_b = true := by
  simp only [q2F_vhi_018_b, cellsOK, root088_m3_q2F_vhi_018_cell000.1, root088_m3_q2F_vhi_018_cell000.2, root088_m3_q2F_vhi_018_cell001.1, root088_m3_q2F_vhi_018_cell001.2, root088_m3_q2F_vhi_018_cell002.1, root088_m3_q2F_vhi_018_cell002.2, root088_m3_q2F_vhi_018_cell003.1, root088_m3_q2F_vhi_018_cell003.2, root088_m3_q2F_vhi_018_cell004.1, root088_m3_q2F_vhi_018_cell004.2, root088_m3_q2F_vhi_018_cell005.1, root088_m3_q2F_vhi_018_cell005.2, root088_m3_q2F_vhi_018_cell006.1, root088_m3_q2F_vhi_018_cell006.2, root088_m3_q2F_vhi_018_cell007.1, root088_m3_q2F_vhi_018_cell007.2, root088_m3_q2F_vhi_018_cell008.1, root088_m3_q2F_vhi_018_cell008.2, root088_m3_q2F_vhi_018_cell009.1, root088_m3_q2F_vhi_018_cell009.2, Bool.true_and]

/-- Breakpoints of cells 190..199 of piece `vhi` (q = 2). -/
def q2F_vhi_019_b : List QF := [
  (479, 640), (959, 1280), (3, 4), (961, 1280),
  (481, 640), (963, 1280), (241, 320), (193, 256),
  (483, 640), (967, 1280), (121, 160)]

private theorem root088_m3_q2F_vhi_019_cell000 :
    qlt (479, 640) (959, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (479, 640) (959, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell001 :
    qlt (959, 1280) (3, 4) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (959, 1280) (3, 4)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell002 :
    qlt (3, 4) (961, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (3, 4) (961, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell003 :
    qlt (961, 1280) (481, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (961, 1280) (481, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell004 :
    qlt (481, 640) (963, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (481, 640) (963, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell005 :
    qlt (963, 1280) (241, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (963, 1280) (241, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell006 :
    qlt (241, 320) (193, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (241, 320) (193, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell007 :
    qlt (193, 256) (483, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (193, 256) (483, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell008 :
    qlt (483, 640) (967, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (483, 640) (967, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_019_cell009 :
    qlt (967, 1280) (121, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (967, 1280) (121, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_019 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_019_b = true := by
  simp only [q2F_vhi_019_b, cellsOK, root088_m3_q2F_vhi_019_cell000.1, root088_m3_q2F_vhi_019_cell000.2, root088_m3_q2F_vhi_019_cell001.1, root088_m3_q2F_vhi_019_cell001.2, root088_m3_q2F_vhi_019_cell002.1, root088_m3_q2F_vhi_019_cell002.2, root088_m3_q2F_vhi_019_cell003.1, root088_m3_q2F_vhi_019_cell003.2, root088_m3_q2F_vhi_019_cell004.1, root088_m3_q2F_vhi_019_cell004.2, root088_m3_q2F_vhi_019_cell005.1, root088_m3_q2F_vhi_019_cell005.2, root088_m3_q2F_vhi_019_cell006.1, root088_m3_q2F_vhi_019_cell006.2, root088_m3_q2F_vhi_019_cell007.1, root088_m3_q2F_vhi_019_cell007.2, root088_m3_q2F_vhi_019_cell008.1, root088_m3_q2F_vhi_019_cell008.2, root088_m3_q2F_vhi_019_cell009.1, root088_m3_q2F_vhi_019_cell009.2, Bool.true_and]

/-- Breakpoints of cells 200..209 of piece `vhi` (q = 2). -/
def q2F_vhi_020_b : List QF := [
  (121, 160), (969, 1280), (97, 128), (971, 1280),
  (243, 320), (973, 1280), (487, 640), (195, 256),
  (61, 80), (977, 1280), (489, 640)]

private theorem root088_m3_q2F_vhi_020_cell000 :
    qlt (121, 160) (969, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (121, 160) (969, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell001 :
    qlt (969, 1280) (97, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (969, 1280) (97, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell002 :
    qlt (97, 128) (971, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (97, 128) (971, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell003 :
    qlt (971, 1280) (243, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (971, 1280) (243, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell004 :
    qlt (243, 320) (973, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (243, 320) (973, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell005 :
    qlt (973, 1280) (487, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (973, 1280) (487, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell006 :
    qlt (487, 640) (195, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (487, 640) (195, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell007 :
    qlt (195, 256) (61, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (195, 256) (61, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell008 :
    qlt (61, 80) (977, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (61, 80) (977, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_020_cell009 :
    qlt (977, 1280) (489, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (977, 1280) (489, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_020 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_020_b = true := by
  simp only [q2F_vhi_020_b, cellsOK, root088_m3_q2F_vhi_020_cell000.1, root088_m3_q2F_vhi_020_cell000.2, root088_m3_q2F_vhi_020_cell001.1, root088_m3_q2F_vhi_020_cell001.2, root088_m3_q2F_vhi_020_cell002.1, root088_m3_q2F_vhi_020_cell002.2, root088_m3_q2F_vhi_020_cell003.1, root088_m3_q2F_vhi_020_cell003.2, root088_m3_q2F_vhi_020_cell004.1, root088_m3_q2F_vhi_020_cell004.2, root088_m3_q2F_vhi_020_cell005.1, root088_m3_q2F_vhi_020_cell005.2, root088_m3_q2F_vhi_020_cell006.1, root088_m3_q2F_vhi_020_cell006.2, root088_m3_q2F_vhi_020_cell007.1, root088_m3_q2F_vhi_020_cell007.2, root088_m3_q2F_vhi_020_cell008.1, root088_m3_q2F_vhi_020_cell008.2, root088_m3_q2F_vhi_020_cell009.1, root088_m3_q2F_vhi_020_cell009.2, Bool.true_and]

/-- Breakpoints of cells 210..219 of piece `vhi` (q = 2). -/
def q2F_vhi_021_b : List QF := [
  (489, 640), (979, 1280), (49, 64), (981, 1280),
  (491, 640), (983, 1280), (123, 160), (197, 256),
  (493, 640), (987, 1280), (247, 320)]

private theorem root088_m3_q2F_vhi_021_cell000 :
    qlt (489, 640) (979, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (489, 640) (979, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell001 :
    qlt (979, 1280) (49, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (979, 1280) (49, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell002 :
    qlt (49, 64) (981, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (49, 64) (981, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell003 :
    qlt (981, 1280) (491, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (981, 1280) (491, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell004 :
    qlt (491, 640) (983, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (491, 640) (983, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell005 :
    qlt (983, 1280) (123, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (983, 1280) (123, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell006 :
    qlt (123, 160) (197, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (123, 160) (197, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell007 :
    qlt (197, 256) (493, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (197, 256) (493, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell008 :
    qlt (493, 640) (987, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (493, 640) (987, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_021_cell009 :
    qlt (987, 1280) (247, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (987, 1280) (247, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_021 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_021_b = true := by
  simp only [q2F_vhi_021_b, cellsOK, root088_m3_q2F_vhi_021_cell000.1, root088_m3_q2F_vhi_021_cell000.2, root088_m3_q2F_vhi_021_cell001.1, root088_m3_q2F_vhi_021_cell001.2, root088_m3_q2F_vhi_021_cell002.1, root088_m3_q2F_vhi_021_cell002.2, root088_m3_q2F_vhi_021_cell003.1, root088_m3_q2F_vhi_021_cell003.2, root088_m3_q2F_vhi_021_cell004.1, root088_m3_q2F_vhi_021_cell004.2, root088_m3_q2F_vhi_021_cell005.1, root088_m3_q2F_vhi_021_cell005.2, root088_m3_q2F_vhi_021_cell006.1, root088_m3_q2F_vhi_021_cell006.2, root088_m3_q2F_vhi_021_cell007.1, root088_m3_q2F_vhi_021_cell007.2, root088_m3_q2F_vhi_021_cell008.1, root088_m3_q2F_vhi_021_cell008.2, root088_m3_q2F_vhi_021_cell009.1, root088_m3_q2F_vhi_021_cell009.2, Bool.true_and]

/-- Breakpoints of cells 220..229 of piece `vhi` (q = 2). -/
def q2F_vhi_022_b : List QF := [
  (247, 320), (989, 1280), (99, 128), (991, 1280),
  (31, 40), (993, 1280), (497, 640), (199, 256),
  (249, 320), (997, 1280), (499, 640)]

private theorem root088_m3_q2F_vhi_022_cell000 :
    qlt (247, 320) (989, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (247, 320) (989, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell001 :
    qlt (989, 1280) (99, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (989, 1280) (99, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell002 :
    qlt (99, 128) (991, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (99, 128) (991, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell003 :
    qlt (991, 1280) (31, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (991, 1280) (31, 40)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell004 :
    qlt (31, 40) (993, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (31, 40) (993, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell005 :
    qlt (993, 1280) (497, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (993, 1280) (497, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell006 :
    qlt (497, 640) (199, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (497, 640) (199, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell007 :
    qlt (199, 256) (249, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (199, 256) (249, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell008 :
    qlt (249, 320) (997, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (249, 320) (997, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_022_cell009 :
    qlt (997, 1280) (499, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (997, 1280) (499, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_022 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_022_b = true := by
  simp only [q2F_vhi_022_b, cellsOK, root088_m3_q2F_vhi_022_cell000.1, root088_m3_q2F_vhi_022_cell000.2, root088_m3_q2F_vhi_022_cell001.1, root088_m3_q2F_vhi_022_cell001.2, root088_m3_q2F_vhi_022_cell002.1, root088_m3_q2F_vhi_022_cell002.2, root088_m3_q2F_vhi_022_cell003.1, root088_m3_q2F_vhi_022_cell003.2, root088_m3_q2F_vhi_022_cell004.1, root088_m3_q2F_vhi_022_cell004.2, root088_m3_q2F_vhi_022_cell005.1, root088_m3_q2F_vhi_022_cell005.2, root088_m3_q2F_vhi_022_cell006.1, root088_m3_q2F_vhi_022_cell006.2, root088_m3_q2F_vhi_022_cell007.1, root088_m3_q2F_vhi_022_cell007.2, root088_m3_q2F_vhi_022_cell008.1, root088_m3_q2F_vhi_022_cell008.2, root088_m3_q2F_vhi_022_cell009.1, root088_m3_q2F_vhi_022_cell009.2, Bool.true_and]

/-- Breakpoints of cells 230..239 of piece `vhi` (q = 2). -/
def q2F_vhi_023_b : List QF := [
  (499, 640), (999, 1280), (25, 32), (1001, 1280),
  (501, 640), (1003, 1280), (251, 320), (201, 256),
  (503, 640), (1007, 1280), (63, 80)]

private theorem root088_m3_q2F_vhi_023_cell000 :
    qlt (499, 640) (999, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (499, 640) (999, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell001 :
    qlt (999, 1280) (25, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (999, 1280) (25, 32)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell002 :
    qlt (25, 32) (1001, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (25, 32) (1001, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell003 :
    qlt (1001, 1280) (501, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1001, 1280) (501, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell004 :
    qlt (501, 640) (1003, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (501, 640) (1003, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell005 :
    qlt (1003, 1280) (251, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1003, 1280) (251, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell006 :
    qlt (251, 320) (201, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (251, 320) (201, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell007 :
    qlt (201, 256) (503, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (201, 256) (503, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell008 :
    qlt (503, 640) (1007, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (503, 640) (1007, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_023_cell009 :
    qlt (1007, 1280) (63, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1007, 1280) (63, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_023 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_023_b = true := by
  simp only [q2F_vhi_023_b, cellsOK, root088_m3_q2F_vhi_023_cell000.1, root088_m3_q2F_vhi_023_cell000.2, root088_m3_q2F_vhi_023_cell001.1, root088_m3_q2F_vhi_023_cell001.2, root088_m3_q2F_vhi_023_cell002.1, root088_m3_q2F_vhi_023_cell002.2, root088_m3_q2F_vhi_023_cell003.1, root088_m3_q2F_vhi_023_cell003.2, root088_m3_q2F_vhi_023_cell004.1, root088_m3_q2F_vhi_023_cell004.2, root088_m3_q2F_vhi_023_cell005.1, root088_m3_q2F_vhi_023_cell005.2, root088_m3_q2F_vhi_023_cell006.1, root088_m3_q2F_vhi_023_cell006.2, root088_m3_q2F_vhi_023_cell007.1, root088_m3_q2F_vhi_023_cell007.2, root088_m3_q2F_vhi_023_cell008.1, root088_m3_q2F_vhi_023_cell008.2, root088_m3_q2F_vhi_023_cell009.1, root088_m3_q2F_vhi_023_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
