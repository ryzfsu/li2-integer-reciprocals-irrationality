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

/-- Breakpoints of cells 210..219 of piece `vlo` (q = 4). -/
def q4F_vlo_021_b : List QF := [
  (2001, 16000), (6433, 51200), (16157, 128000), (32463, 256000),
  (8153, 64000), (32761, 256000), (3291, 25600), (33059, 256000),
  (4151, 32000), (33357, 256000), (16753, 128000)]

private theorem root088_m3_q4F_vlo_021_cell000 :
    qlt (2001, 16000) (6433, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2001, 16000) (6433, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell001 :
    qlt (6433, 51200) (16157, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6433, 51200) (16157, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell002 :
    qlt (16157, 128000) (32463, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16157, 128000) (32463, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell003 :
    qlt (32463, 256000) (8153, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32463, 256000) (8153, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell004 :
    qlt (8153, 64000) (32761, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8153, 64000) (32761, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell005 :
    qlt (32761, 256000) (3291, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32761, 256000) (3291, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell006 :
    qlt (3291, 25600) (33059, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3291, 25600) (33059, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell007 :
    qlt (33059, 256000) (4151, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33059, 256000) (4151, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell008 :
    qlt (4151, 32000) (33357, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4151, 32000) (33357, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_021_cell009 :
    qlt (33357, 256000) (16753, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33357, 256000) (16753, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_021 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_021_b = true := by
  simp only [q4F_vlo_021_b, cellsOK, root088_m3_q4F_vlo_021_cell000.1, root088_m3_q4F_vlo_021_cell000.2, root088_m3_q4F_vlo_021_cell001.1, root088_m3_q4F_vlo_021_cell001.2, root088_m3_q4F_vlo_021_cell002.1, root088_m3_q4F_vlo_021_cell002.2, root088_m3_q4F_vlo_021_cell003.1, root088_m3_q4F_vlo_021_cell003.2, root088_m3_q4F_vlo_021_cell004.1, root088_m3_q4F_vlo_021_cell004.2, root088_m3_q4F_vlo_021_cell005.1, root088_m3_q4F_vlo_021_cell005.2, root088_m3_q4F_vlo_021_cell006.1, root088_m3_q4F_vlo_021_cell006.2, root088_m3_q4F_vlo_021_cell007.1, root088_m3_q4F_vlo_021_cell007.2, root088_m3_q4F_vlo_021_cell008.1, root088_m3_q4F_vlo_021_cell008.2, root088_m3_q4F_vlo_021_cell009.1, root088_m3_q4F_vlo_021_cell009.2, Bool.true_and]

/-- Breakpoints of cells 220..229 of piece `vlo` (q = 4). -/
def q4F_vlo_022_b : List QF := [
  (16753, 128000), (6731, 51200), (8451, 64000), (33953, 256000),
  (17051, 128000), (34251, 256000), (43, 320), (34549, 256000),
  (17349, 128000), (34847, 256000), (8749, 64000)]

private theorem root088_m3_q4F_vlo_022_cell000 :
    qlt (16753, 128000) (6731, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16753, 128000) (6731, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell001 :
    qlt (6731, 51200) (8451, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6731, 51200) (8451, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell002 :
    qlt (8451, 64000) (33953, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8451, 64000) (33953, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell003 :
    qlt (33953, 256000) (17051, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33953, 256000) (17051, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell004 :
    qlt (17051, 128000) (34251, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17051, 128000) (34251, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell005 :
    qlt (34251, 256000) (43, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34251, 256000) (43, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell006 :
    qlt (43, 320) (34549, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (43, 320) (34549, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell007 :
    qlt (34549, 256000) (17349, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34549, 256000) (17349, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell008 :
    qlt (17349, 128000) (34847, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17349, 128000) (34847, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_022_cell009 :
    qlt (34847, 256000) (8749, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34847, 256000) (8749, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_022 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_022_b = true := by
  simp only [q4F_vlo_022_b, cellsOK, root088_m3_q4F_vlo_022_cell000.1, root088_m3_q4F_vlo_022_cell000.2, root088_m3_q4F_vlo_022_cell001.1, root088_m3_q4F_vlo_022_cell001.2, root088_m3_q4F_vlo_022_cell002.1, root088_m3_q4F_vlo_022_cell002.2, root088_m3_q4F_vlo_022_cell003.1, root088_m3_q4F_vlo_022_cell003.2, root088_m3_q4F_vlo_022_cell004.1, root088_m3_q4F_vlo_022_cell004.2, root088_m3_q4F_vlo_022_cell005.1, root088_m3_q4F_vlo_022_cell005.2, root088_m3_q4F_vlo_022_cell006.1, root088_m3_q4F_vlo_022_cell006.2, root088_m3_q4F_vlo_022_cell007.1, root088_m3_q4F_vlo_022_cell007.2, root088_m3_q4F_vlo_022_cell008.1, root088_m3_q4F_vlo_022_cell008.2, root088_m3_q4F_vlo_022_cell009.1, root088_m3_q4F_vlo_022_cell009.2, Bool.true_and]

/-- Breakpoints of cells 230..239 of piece `vlo` (q = 4). -/
def q4F_vlo_023_b : List QF := [
  (8749, 64000), (7029, 51200), (17647, 128000), (35443, 256000),
  (4449, 32000), (35741, 256000), (3589, 25600), (36039, 256000),
  (9047, 64000), (36337, 256000), (18243, 128000)]

private theorem root088_m3_q4F_vlo_023_cell000 :
    qlt (8749, 64000) (7029, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8749, 64000) (7029, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell001 :
    qlt (7029, 51200) (17647, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7029, 51200) (17647, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell002 :
    qlt (17647, 128000) (35443, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17647, 128000) (35443, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell003 :
    qlt (35443, 256000) (4449, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35443, 256000) (4449, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell004 :
    qlt (4449, 32000) (35741, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4449, 32000) (35741, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell005 :
    qlt (35741, 256000) (3589, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (35741, 256000) (3589, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell006 :
    qlt (3589, 25600) (36039, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3589, 25600) (36039, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell007 :
    qlt (36039, 256000) (9047, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36039, 256000) (9047, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell008 :
    qlt (9047, 64000) (36337, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9047, 64000) (36337, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_023_cell009 :
    qlt (36337, 256000) (18243, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36337, 256000) (18243, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_023 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_023_b = true := by
  simp only [q4F_vlo_023_b, cellsOK, root088_m3_q4F_vlo_023_cell000.1, root088_m3_q4F_vlo_023_cell000.2, root088_m3_q4F_vlo_023_cell001.1, root088_m3_q4F_vlo_023_cell001.2, root088_m3_q4F_vlo_023_cell002.1, root088_m3_q4F_vlo_023_cell002.2, root088_m3_q4F_vlo_023_cell003.1, root088_m3_q4F_vlo_023_cell003.2, root088_m3_q4F_vlo_023_cell004.1, root088_m3_q4F_vlo_023_cell004.2, root088_m3_q4F_vlo_023_cell005.1, root088_m3_q4F_vlo_023_cell005.2, root088_m3_q4F_vlo_023_cell006.1, root088_m3_q4F_vlo_023_cell006.2, root088_m3_q4F_vlo_023_cell007.1, root088_m3_q4F_vlo_023_cell007.2, root088_m3_q4F_vlo_023_cell008.1, root088_m3_q4F_vlo_023_cell008.2, root088_m3_q4F_vlo_023_cell009.1, root088_m3_q4F_vlo_023_cell009.2, Bool.true_and]

/-- Breakpoints of cells 240..249 of piece `vlo` (q = 4). -/
def q4F_vlo_024_b : List QF := [
  (18243, 128000), (7327, 51200), (2299, 16000), (36933, 256000),
  (18541, 128000), (37231, 256000), (1869, 12800), (37529, 256000),
  (18839, 128000), (37827, 256000), (4747, 32000)]

private theorem root088_m3_q4F_vlo_024_cell000 :
    qlt (18243, 128000) (7327, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18243, 128000) (7327, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell001 :
    qlt (7327, 51200) (2299, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7327, 51200) (2299, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell002 :
    qlt (2299, 16000) (36933, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2299, 16000) (36933, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell003 :
    qlt (36933, 256000) (18541, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (36933, 256000) (18541, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell004 :
    qlt (18541, 128000) (37231, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18541, 128000) (37231, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell005 :
    qlt (37231, 256000) (1869, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37231, 256000) (1869, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell006 :
    qlt (1869, 12800) (37529, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1869, 12800) (37529, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell007 :
    qlt (37529, 256000) (18839, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37529, 256000) (18839, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell008 :
    qlt (18839, 128000) (37827, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (18839, 128000) (37827, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_024_cell009 :
    qlt (37827, 256000) (4747, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (37827, 256000) (4747, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_024 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_024_b = true := by
  simp only [q4F_vlo_024_b, cellsOK, root088_m3_q4F_vlo_024_cell000.1, root088_m3_q4F_vlo_024_cell000.2, root088_m3_q4F_vlo_024_cell001.1, root088_m3_q4F_vlo_024_cell001.2, root088_m3_q4F_vlo_024_cell002.1, root088_m3_q4F_vlo_024_cell002.2, root088_m3_q4F_vlo_024_cell003.1, root088_m3_q4F_vlo_024_cell003.2, root088_m3_q4F_vlo_024_cell004.1, root088_m3_q4F_vlo_024_cell004.2, root088_m3_q4F_vlo_024_cell005.1, root088_m3_q4F_vlo_024_cell005.2, root088_m3_q4F_vlo_024_cell006.1, root088_m3_q4F_vlo_024_cell006.2, root088_m3_q4F_vlo_024_cell007.1, root088_m3_q4F_vlo_024_cell007.2, root088_m3_q4F_vlo_024_cell008.1, root088_m3_q4F_vlo_024_cell008.2, root088_m3_q4F_vlo_024_cell009.1, root088_m3_q4F_vlo_024_cell009.2, Bool.true_and]

/-- Breakpoints of cells 250..259 of piece `vlo` (q = 4). -/
def q4F_vlo_025_b : List QF := [
  (4747, 32000), (305, 2048), (19137, 128000), (38423, 256000),
  (9643, 64000), (38721, 256000), (3887, 25600), (39019, 256000),
  (153, 1000), (39317, 256000), (19733, 128000)]

private theorem root088_m3_q4F_vlo_025_cell000 :
    qlt (4747, 32000) (305, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4747, 32000) (305, 2048)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell001 :
    qlt (305, 2048) (19137, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (305, 2048) (19137, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell002 :
    qlt (19137, 128000) (38423, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (19137, 128000) (38423, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell003 :
    qlt (38423, 256000) (9643, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (38423, 256000) (9643, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell004 :
    qlt (9643, 64000) (38721, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9643, 64000) (38721, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell005 :
    qlt (38721, 256000) (3887, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (38721, 256000) (3887, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell006 :
    qlt (3887, 25600) (39019, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3887, 25600) (39019, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell007 :
    qlt (39019, 256000) (153, 1000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39019, 256000) (153, 1000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell008 :
    qlt (153, 1000) (39317, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (153, 1000) (39317, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_025_cell009 :
    qlt (39317, 256000) (19733, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39317, 256000) (19733, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_025 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_025_b = true := by
  simp only [q4F_vlo_025_b, cellsOK, root088_m3_q4F_vlo_025_cell000.1, root088_m3_q4F_vlo_025_cell000.2, root088_m3_q4F_vlo_025_cell001.1, root088_m3_q4F_vlo_025_cell001.2, root088_m3_q4F_vlo_025_cell002.1, root088_m3_q4F_vlo_025_cell002.2, root088_m3_q4F_vlo_025_cell003.1, root088_m3_q4F_vlo_025_cell003.2, root088_m3_q4F_vlo_025_cell004.1, root088_m3_q4F_vlo_025_cell004.2, root088_m3_q4F_vlo_025_cell005.1, root088_m3_q4F_vlo_025_cell005.2, root088_m3_q4F_vlo_025_cell006.1, root088_m3_q4F_vlo_025_cell006.2, root088_m3_q4F_vlo_025_cell007.1, root088_m3_q4F_vlo_025_cell007.2, root088_m3_q4F_vlo_025_cell008.1, root088_m3_q4F_vlo_025_cell008.2, root088_m3_q4F_vlo_025_cell009.1, root088_m3_q4F_vlo_025_cell009.2, Bool.true_and]

/-- Breakpoints of cells 260..269 of piece `vlo` (q = 4). -/
def q4F_vlo_026_b : List QF := [
  (19733, 128000), (7923, 51200), (9941, 64000), (39913, 256000),
  (20031, 128000), (40211, 256000), (1009, 6400), (40509, 256000),
  (20329, 128000), (40807, 256000), (10239, 64000)]

private theorem root088_m3_q4F_vlo_026_cell000 :
    qlt (19733, 128000) (7923, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (19733, 128000) (7923, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell001 :
    qlt (7923, 51200) (9941, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7923, 51200) (9941, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell002 :
    qlt (9941, 64000) (39913, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (9941, 64000) (39913, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell003 :
    qlt (39913, 256000) (20031, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (39913, 256000) (20031, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell004 :
    qlt (20031, 128000) (40211, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20031, 128000) (40211, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell005 :
    qlt (40211, 256000) (1009, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (40211, 256000) (1009, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell006 :
    qlt (1009, 6400) (40509, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1009, 6400) (40509, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell007 :
    qlt (40509, 256000) (20329, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (40509, 256000) (20329, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell008 :
    qlt (20329, 128000) (40807, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20329, 128000) (40807, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_026_cell009 :
    qlt (40807, 256000) (10239, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (40807, 256000) (10239, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_026 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_026_b = true := by
  simp only [q4F_vlo_026_b, cellsOK, root088_m3_q4F_vlo_026_cell000.1, root088_m3_q4F_vlo_026_cell000.2, root088_m3_q4F_vlo_026_cell001.1, root088_m3_q4F_vlo_026_cell001.2, root088_m3_q4F_vlo_026_cell002.1, root088_m3_q4F_vlo_026_cell002.2, root088_m3_q4F_vlo_026_cell003.1, root088_m3_q4F_vlo_026_cell003.2, root088_m3_q4F_vlo_026_cell004.1, root088_m3_q4F_vlo_026_cell004.2, root088_m3_q4F_vlo_026_cell005.1, root088_m3_q4F_vlo_026_cell005.2, root088_m3_q4F_vlo_026_cell006.1, root088_m3_q4F_vlo_026_cell006.2, root088_m3_q4F_vlo_026_cell007.1, root088_m3_q4F_vlo_026_cell007.2, root088_m3_q4F_vlo_026_cell008.1, root088_m3_q4F_vlo_026_cell008.2, root088_m3_q4F_vlo_026_cell009.1, root088_m3_q4F_vlo_026_cell009.2, Bool.true_and]

/-- Breakpoints of cells 270..279 of piece `vlo` (q = 4). -/
def q4F_vlo_027_b : List QF := [
  (10239, 64000), (8221, 51200), (20627, 128000), (41403, 256000),
  (2597, 16000), (41701, 256000), (837, 5120), (41999, 256000),
  (10537, 64000), (42297, 256000), (21223, 128000)]

private theorem root088_m3_q4F_vlo_027_cell000 :
    qlt (10239, 64000) (8221, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10239, 64000) (8221, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell001 :
    qlt (8221, 51200) (20627, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8221, 51200) (20627, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell002 :
    qlt (20627, 128000) (41403, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (20627, 128000) (41403, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell003 :
    qlt (41403, 256000) (2597, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (41403, 256000) (2597, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell004 :
    qlt (2597, 16000) (41701, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2597, 16000) (41701, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell005 :
    qlt (41701, 256000) (837, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (41701, 256000) (837, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell006 :
    qlt (837, 5120) (41999, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (837, 5120) (41999, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell007 :
    qlt (41999, 256000) (10537, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (41999, 256000) (10537, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell008 :
    qlt (10537, 64000) (42297, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10537, 64000) (42297, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_027_cell009 :
    qlt (42297, 256000) (21223, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (42297, 256000) (21223, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_027 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_027_b = true := by
  simp only [q4F_vlo_027_b, cellsOK, root088_m3_q4F_vlo_027_cell000.1, root088_m3_q4F_vlo_027_cell000.2, root088_m3_q4F_vlo_027_cell001.1, root088_m3_q4F_vlo_027_cell001.2, root088_m3_q4F_vlo_027_cell002.1, root088_m3_q4F_vlo_027_cell002.2, root088_m3_q4F_vlo_027_cell003.1, root088_m3_q4F_vlo_027_cell003.2, root088_m3_q4F_vlo_027_cell004.1, root088_m3_q4F_vlo_027_cell004.2, root088_m3_q4F_vlo_027_cell005.1, root088_m3_q4F_vlo_027_cell005.2, root088_m3_q4F_vlo_027_cell006.1, root088_m3_q4F_vlo_027_cell006.2, root088_m3_q4F_vlo_027_cell007.1, root088_m3_q4F_vlo_027_cell007.2, root088_m3_q4F_vlo_027_cell008.1, root088_m3_q4F_vlo_027_cell008.2, root088_m3_q4F_vlo_027_cell009.1, root088_m3_q4F_vlo_027_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
