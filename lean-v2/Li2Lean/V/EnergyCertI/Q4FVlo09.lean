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

/-- Breakpoints of cells 630..639 of piece `vlo` (q = 4). -/
def q4F_vlo_063_b : List QF := [
  (14019, 25600), (17561, 32000), (70393, 128000), (35271, 64000),
  (70691, 128000), (1771, 3200), (70989, 128000), (35569, 64000),
  (71287, 128000), (17859, 32000), (14317, 25600)]

private theorem root088_m3_q4F_vlo_063_cell000 :
    qlt (14019, 25600) (17561, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14019, 25600) (17561, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell001 :
    qlt (17561, 32000) (70393, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17561, 32000) (70393, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell002 :
    qlt (70393, 128000) (35271, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (70393, 128000) (35271, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell003 :
    qlt (35271, 64000) (70691, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35271, 64000) (70691, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell004 :
    qlt (70691, 128000) (1771, 3200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (70691, 128000) (1771, 3200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell005 :
    qlt (1771, 3200) (70989, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1771, 3200) (70989, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell006 :
    qlt (70989, 128000) (35569, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (70989, 128000) (35569, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell007 :
    qlt (35569, 64000) (71287, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35569, 64000) (71287, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell008 :
    qlt (71287, 128000) (17859, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (71287, 128000) (17859, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_063_cell009 :
    qlt (17859, 32000) (14317, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17859, 32000) (14317, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_063 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_063_b = true := by
  simp only [q4F_vlo_063_b, cellsOK, root088_m3_q4F_vlo_063_cell000.1, root088_m3_q4F_vlo_063_cell000.2, root088_m3_q4F_vlo_063_cell001.1, root088_m3_q4F_vlo_063_cell001.2, root088_m3_q4F_vlo_063_cell002.1, root088_m3_q4F_vlo_063_cell002.2, root088_m3_q4F_vlo_063_cell003.1, root088_m3_q4F_vlo_063_cell003.2, root088_m3_q4F_vlo_063_cell004.1, root088_m3_q4F_vlo_063_cell004.2, root088_m3_q4F_vlo_063_cell005.1, root088_m3_q4F_vlo_063_cell005.2, root088_m3_q4F_vlo_063_cell006.1, root088_m3_q4F_vlo_063_cell006.2, root088_m3_q4F_vlo_063_cell007.1, root088_m3_q4F_vlo_063_cell007.2, root088_m3_q4F_vlo_063_cell008.1, root088_m3_q4F_vlo_063_cell008.2, root088_m3_q4F_vlo_063_cell009.1, root088_m3_q4F_vlo_063_cell009.2, Bool.true_and]

/-- Breakpoints of cells 640..649 of piece `vlo` (q = 4). -/
def q4F_vlo_064_b : List QF := [
  (14317, 25600), (35867, 64000), (71883, 128000), (2251, 4000),
  (72181, 128000), (7233, 12800), (72479, 128000), (18157, 32000),
  (72777, 128000), (36463, 64000), (2923, 5120)]

private theorem root088_m3_q4F_vlo_064_cell000 :
    qlt (14317, 25600) (35867, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14317, 25600) (35867, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell001 :
    qlt (35867, 64000) (71883, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35867, 64000) (71883, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell002 :
    qlt (71883, 128000) (2251, 4000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (71883, 128000) (2251, 4000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell003 :
    qlt (2251, 4000) (72181, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2251, 4000) (72181, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell004 :
    qlt (72181, 128000) (7233, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (72181, 128000) (7233, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell005 :
    qlt (7233, 12800) (72479, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7233, 12800) (72479, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell006 :
    qlt (72479, 128000) (18157, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (72479, 128000) (18157, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell007 :
    qlt (18157, 32000) (72777, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18157, 32000) (72777, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell008 :
    qlt (72777, 128000) (36463, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (72777, 128000) (36463, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_064_cell009 :
    qlt (36463, 64000) (2923, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36463, 64000) (2923, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_064 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_064_b = true := by
  simp only [q4F_vlo_064_b, cellsOK, root088_m3_q4F_vlo_064_cell000.1, root088_m3_q4F_vlo_064_cell000.2, root088_m3_q4F_vlo_064_cell001.1, root088_m3_q4F_vlo_064_cell001.2, root088_m3_q4F_vlo_064_cell002.1, root088_m3_q4F_vlo_064_cell002.2, root088_m3_q4F_vlo_064_cell003.1, root088_m3_q4F_vlo_064_cell003.2, root088_m3_q4F_vlo_064_cell004.1, root088_m3_q4F_vlo_064_cell004.2, root088_m3_q4F_vlo_064_cell005.1, root088_m3_q4F_vlo_064_cell005.2, root088_m3_q4F_vlo_064_cell006.1, root088_m3_q4F_vlo_064_cell006.2, root088_m3_q4F_vlo_064_cell007.1, root088_m3_q4F_vlo_064_cell007.2, root088_m3_q4F_vlo_064_cell008.1, root088_m3_q4F_vlo_064_cell008.2, root088_m3_q4F_vlo_064_cell009.1, root088_m3_q4F_vlo_064_cell009.2, Bool.true_and]

/-- Breakpoints of cells 650..659 of piece `vlo` (q = 4). -/
def q4F_vlo_065_b : List QF := [
  (2923, 5120), (9153, 16000), (73373, 128000), (36761, 64000),
  (73671, 128000), (3691, 6400), (73969, 128000), (37059, 64000),
  (74267, 128000), (4651, 8000), (14913, 25600)]

private theorem root088_m3_q4F_vlo_065_cell000 :
    qlt (2923, 5120) (9153, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2923, 5120) (9153, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell001 :
    qlt (9153, 16000) (73373, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9153, 16000) (73373, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell002 :
    qlt (73373, 128000) (36761, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (73373, 128000) (36761, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell003 :
    qlt (36761, 64000) (73671, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36761, 64000) (73671, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell004 :
    qlt (73671, 128000) (3691, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (73671, 128000) (3691, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell005 :
    qlt (3691, 6400) (73969, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3691, 6400) (73969, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell006 :
    qlt (73969, 128000) (37059, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (73969, 128000) (37059, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell007 :
    qlt (37059, 64000) (74267, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37059, 64000) (74267, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell008 :
    qlt (74267, 128000) (4651, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (74267, 128000) (4651, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_065_cell009 :
    qlt (4651, 8000) (14913, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4651, 8000) (14913, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_065 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_065_b = true := by
  simp only [q4F_vlo_065_b, cellsOK, root088_m3_q4F_vlo_065_cell000.1, root088_m3_q4F_vlo_065_cell000.2, root088_m3_q4F_vlo_065_cell001.1, root088_m3_q4F_vlo_065_cell001.2, root088_m3_q4F_vlo_065_cell002.1, root088_m3_q4F_vlo_065_cell002.2, root088_m3_q4F_vlo_065_cell003.1, root088_m3_q4F_vlo_065_cell003.2, root088_m3_q4F_vlo_065_cell004.1, root088_m3_q4F_vlo_065_cell004.2, root088_m3_q4F_vlo_065_cell005.1, root088_m3_q4F_vlo_065_cell005.2, root088_m3_q4F_vlo_065_cell006.1, root088_m3_q4F_vlo_065_cell006.2, root088_m3_q4F_vlo_065_cell007.1, root088_m3_q4F_vlo_065_cell007.2, root088_m3_q4F_vlo_065_cell008.1, root088_m3_q4F_vlo_065_cell008.2, root088_m3_q4F_vlo_065_cell009.1, root088_m3_q4F_vlo_065_cell009.2, Bool.true_and]

/-- Breakpoints of cells 660..669 of piece `vlo` (q = 4). -/
def q4F_vlo_066_b : List QF := [
  (14913, 25600), (37357, 64000), (74863, 128000), (18753, 32000),
  (75161, 128000), (7531, 12800), (75459, 128000), (9451, 16000),
  (75757, 128000), (37953, 64000), (15211, 25600)]

private theorem root088_m3_q4F_vlo_066_cell000 :
    qlt (14913, 25600) (37357, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14913, 25600) (37357, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell001 :
    qlt (37357, 64000) (74863, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37357, 64000) (74863, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell002 :
    qlt (74863, 128000) (18753, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (74863, 128000) (18753, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell003 :
    qlt (18753, 32000) (75161, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18753, 32000) (75161, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell004 :
    qlt (75161, 128000) (7531, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (75161, 128000) (7531, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell005 :
    qlt (7531, 12800) (75459, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7531, 12800) (75459, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell006 :
    qlt (75459, 128000) (9451, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (75459, 128000) (9451, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell007 :
    qlt (9451, 16000) (75757, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9451, 16000) (75757, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell008 :
    qlt (75757, 128000) (37953, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (75757, 128000) (37953, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_066_cell009 :
    qlt (37953, 64000) (15211, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37953, 64000) (15211, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_066 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_066_b = true := by
  simp only [q4F_vlo_066_b, cellsOK, root088_m3_q4F_vlo_066_cell000.1, root088_m3_q4F_vlo_066_cell000.2, root088_m3_q4F_vlo_066_cell001.1, root088_m3_q4F_vlo_066_cell001.2, root088_m3_q4F_vlo_066_cell002.1, root088_m3_q4F_vlo_066_cell002.2, root088_m3_q4F_vlo_066_cell003.1, root088_m3_q4F_vlo_066_cell003.2, root088_m3_q4F_vlo_066_cell004.1, root088_m3_q4F_vlo_066_cell004.2, root088_m3_q4F_vlo_066_cell005.1, root088_m3_q4F_vlo_066_cell005.2, root088_m3_q4F_vlo_066_cell006.1, root088_m3_q4F_vlo_066_cell006.2, root088_m3_q4F_vlo_066_cell007.1, root088_m3_q4F_vlo_066_cell007.2, root088_m3_q4F_vlo_066_cell008.1, root088_m3_q4F_vlo_066_cell008.2, root088_m3_q4F_vlo_066_cell009.1, root088_m3_q4F_vlo_066_cell009.2, Bool.true_and]

/-- Breakpoints of cells 670..674 of piece `vlo` (q = 4). -/
def q4F_vlo_067_b : List QF := [
  (15211, 25600), (19051, 32000), (76353, 128000), (38251, 64000),
  (76651, 128000), (3, 5)]

private theorem root088_m3_q4F_vlo_067_cell000 :
    qlt (15211, 25600) (19051, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15211, 25600) (19051, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_067_cell001 :
    qlt (19051, 32000) (76353, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (19051, 32000) (76353, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_067_cell002 :
    qlt (76353, 128000) (38251, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (76353, 128000) (38251, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_067_cell003 :
    qlt (38251, 64000) (76651, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (38251, 64000) (76651, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_067_cell004 :
    qlt (76651, 128000) (3, 5) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (76651, 128000) (3, 5)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 5 cells, about 1135 transcendental evaluations (field mode). -/
theorem q4F_vlo_067 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_067_b = true := by
  simp only [q4F_vlo_067_b, cellsOK, root088_m3_q4F_vlo_067_cell000.1, root088_m3_q4F_vlo_067_cell000.2, root088_m3_q4F_vlo_067_cell001.1, root088_m3_q4F_vlo_067_cell001.2, root088_m3_q4F_vlo_067_cell002.1, root088_m3_q4F_vlo_067_cell002.2, root088_m3_q4F_vlo_067_cell003.1, root088_m3_q4F_vlo_067_cell003.2, root088_m3_q4F_vlo_067_cell004.1, root088_m3_q4F_vlo_067_cell004.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
