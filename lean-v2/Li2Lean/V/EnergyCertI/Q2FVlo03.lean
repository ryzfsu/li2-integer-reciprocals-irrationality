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

/-- Breakpoints of cells 180..189 of piece `vlo` (q = 2). -/
def q2F_vlo_018_b : List QF := [
  (539, 5120), (27099, 256000), (1703, 16000), (27397, 256000),
  (13773, 128000), (5539, 51200), (6961, 64000), (27993, 256000),
  (14071, 128000), (28291, 256000), (711, 6400)]

private theorem root088_m3_q2F_vlo_018_cell000 :
    qlt (539, 5120) (27099, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (539, 5120) (27099, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell001 :
    qlt (27099, 256000) (1703, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27099, 256000) (1703, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell002 :
    qlt (1703, 16000) (27397, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1703, 16000) (27397, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell003 :
    qlt (27397, 256000) (13773, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27397, 256000) (13773, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell004 :
    qlt (13773, 128000) (5539, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13773, 128000) (5539, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell005 :
    qlt (5539, 51200) (6961, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5539, 51200) (6961, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell006 :
    qlt (6961, 64000) (27993, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6961, 64000) (27993, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell007 :
    qlt (27993, 256000) (14071, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (27993, 256000) (14071, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell008 :
    qlt (14071, 128000) (28291, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14071, 128000) (28291, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_018_cell009 :
    qlt (28291, 256000) (711, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28291, 256000) (711, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_018 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_018_b = true := by
  simp only [q2F_vlo_018_b, cellsOK, root088_m3_q2F_vlo_018_cell000.1, root088_m3_q2F_vlo_018_cell000.2, root088_m3_q2F_vlo_018_cell001.1, root088_m3_q2F_vlo_018_cell001.2, root088_m3_q2F_vlo_018_cell002.1, root088_m3_q2F_vlo_018_cell002.2, root088_m3_q2F_vlo_018_cell003.1, root088_m3_q2F_vlo_018_cell003.2, root088_m3_q2F_vlo_018_cell004.1, root088_m3_q2F_vlo_018_cell004.2, root088_m3_q2F_vlo_018_cell005.1, root088_m3_q2F_vlo_018_cell005.2, root088_m3_q2F_vlo_018_cell006.1, root088_m3_q2F_vlo_018_cell006.2, root088_m3_q2F_vlo_018_cell007.1, root088_m3_q2F_vlo_018_cell007.2, root088_m3_q2F_vlo_018_cell008.1, root088_m3_q2F_vlo_018_cell008.2, root088_m3_q2F_vlo_018_cell009.1, root088_m3_q2F_vlo_018_cell009.2, Bool.true_and]

/-- Breakpoints of cells 190..199 of piece `vlo` (q = 2). -/
def q2F_vlo_019_b : List QF := [
  (711, 6400), (28589, 256000), (14369, 128000), (28887, 256000),
  (7259, 64000), (5837, 51200), (14667, 128000), (29483, 256000),
  (463, 4000), (29781, 256000), (2993, 25600)]

private theorem root088_m3_q2F_vlo_019_cell000 :
    qlt (711, 6400) (28589, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (711, 6400) (28589, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell001 :
    qlt (28589, 256000) (14369, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28589, 256000) (14369, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell002 :
    qlt (14369, 128000) (28887, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14369, 128000) (28887, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell003 :
    qlt (28887, 256000) (7259, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (28887, 256000) (7259, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell004 :
    qlt (7259, 64000) (5837, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7259, 64000) (5837, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell005 :
    qlt (5837, 51200) (14667, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5837, 51200) (14667, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell006 :
    qlt (14667, 128000) (29483, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14667, 128000) (29483, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell007 :
    qlt (29483, 256000) (463, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29483, 256000) (463, 4000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell008 :
    qlt (463, 4000) (29781, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (463, 4000) (29781, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_019_cell009 :
    qlt (29781, 256000) (2993, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (29781, 256000) (2993, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_019 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_019_b = true := by
  simp only [q2F_vlo_019_b, cellsOK, root088_m3_q2F_vlo_019_cell000.1, root088_m3_q2F_vlo_019_cell000.2, root088_m3_q2F_vlo_019_cell001.1, root088_m3_q2F_vlo_019_cell001.2, root088_m3_q2F_vlo_019_cell002.1, root088_m3_q2F_vlo_019_cell002.2, root088_m3_q2F_vlo_019_cell003.1, root088_m3_q2F_vlo_019_cell003.2, root088_m3_q2F_vlo_019_cell004.1, root088_m3_q2F_vlo_019_cell004.2, root088_m3_q2F_vlo_019_cell005.1, root088_m3_q2F_vlo_019_cell005.2, root088_m3_q2F_vlo_019_cell006.1, root088_m3_q2F_vlo_019_cell006.2, root088_m3_q2F_vlo_019_cell007.1, root088_m3_q2F_vlo_019_cell007.2, root088_m3_q2F_vlo_019_cell008.1, root088_m3_q2F_vlo_019_cell008.2, root088_m3_q2F_vlo_019_cell009.1, root088_m3_q2F_vlo_019_cell009.2, Bool.true_and]

/-- Breakpoints of cells 200..209 of piece `vlo` (q = 2). -/
def q2F_vlo_020_b : List QF := [
  (2993, 25600), (30079, 256000), (7557, 64000), (30377, 256000),
  (15263, 128000), (1227, 10240), (3853, 32000), (30973, 256000),
  (15561, 128000), (31271, 256000), (1571, 12800)]

private theorem root088_m3_q2F_vlo_020_cell000 :
    qlt (2993, 25600) (30079, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2993, 25600) (30079, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell001 :
    qlt (30079, 256000) (7557, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30079, 256000) (7557, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell002 :
    qlt (7557, 64000) (30377, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7557, 64000) (30377, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell003 :
    qlt (30377, 256000) (15263, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30377, 256000) (15263, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell004 :
    qlt (15263, 128000) (1227, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15263, 128000) (1227, 10240)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell005 :
    qlt (1227, 10240) (3853, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1227, 10240) (3853, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell006 :
    qlt (3853, 32000) (30973, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3853, 32000) (30973, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell007 :
    qlt (30973, 256000) (15561, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (30973, 256000) (15561, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell008 :
    qlt (15561, 128000) (31271, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15561, 128000) (31271, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_020_cell009 :
    qlt (31271, 256000) (1571, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31271, 256000) (1571, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_020 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_020_b = true := by
  simp only [q2F_vlo_020_b, cellsOK, root088_m3_q2F_vlo_020_cell000.1, root088_m3_q2F_vlo_020_cell000.2, root088_m3_q2F_vlo_020_cell001.1, root088_m3_q2F_vlo_020_cell001.2, root088_m3_q2F_vlo_020_cell002.1, root088_m3_q2F_vlo_020_cell002.2, root088_m3_q2F_vlo_020_cell003.1, root088_m3_q2F_vlo_020_cell003.2, root088_m3_q2F_vlo_020_cell004.1, root088_m3_q2F_vlo_020_cell004.2, root088_m3_q2F_vlo_020_cell005.1, root088_m3_q2F_vlo_020_cell005.2, root088_m3_q2F_vlo_020_cell006.1, root088_m3_q2F_vlo_020_cell006.2, root088_m3_q2F_vlo_020_cell007.1, root088_m3_q2F_vlo_020_cell007.2, root088_m3_q2F_vlo_020_cell008.1, root088_m3_q2F_vlo_020_cell008.2, root088_m3_q2F_vlo_020_cell009.1, root088_m3_q2F_vlo_020_cell009.2, Bool.true_and]

/-- Breakpoints of cells 210..219 of piece `vlo` (q = 2). -/
def q2F_vlo_021_b : List QF := [
  (1571, 12800), (31569, 256000), (15859, 128000), (31867, 256000),
  (2001, 16000), (6433, 51200), (16157, 128000), (32463, 256000),
  (8153, 64000), (32761, 256000), (3291, 25600)]

private theorem root088_m3_q2F_vlo_021_cell000 :
    qlt (1571, 12800) (31569, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1571, 12800) (31569, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell001 :
    qlt (31569, 256000) (15859, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31569, 256000) (15859, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell002 :
    qlt (15859, 128000) (31867, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15859, 128000) (31867, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell003 :
    qlt (31867, 256000) (2001, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31867, 256000) (2001, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell004 :
    qlt (2001, 16000) (6433, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2001, 16000) (6433, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell005 :
    qlt (6433, 51200) (16157, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6433, 51200) (16157, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell006 :
    qlt (16157, 128000) (32463, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16157, 128000) (32463, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell007 :
    qlt (32463, 256000) (8153, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32463, 256000) (8153, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell008 :
    qlt (8153, 64000) (32761, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8153, 64000) (32761, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_021_cell009 :
    qlt (32761, 256000) (3291, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32761, 256000) (3291, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_021 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_021_b = true := by
  simp only [q2F_vlo_021_b, cellsOK, root088_m3_q2F_vlo_021_cell000.1, root088_m3_q2F_vlo_021_cell000.2, root088_m3_q2F_vlo_021_cell001.1, root088_m3_q2F_vlo_021_cell001.2, root088_m3_q2F_vlo_021_cell002.1, root088_m3_q2F_vlo_021_cell002.2, root088_m3_q2F_vlo_021_cell003.1, root088_m3_q2F_vlo_021_cell003.2, root088_m3_q2F_vlo_021_cell004.1, root088_m3_q2F_vlo_021_cell004.2, root088_m3_q2F_vlo_021_cell005.1, root088_m3_q2F_vlo_021_cell005.2, root088_m3_q2F_vlo_021_cell006.1, root088_m3_q2F_vlo_021_cell006.2, root088_m3_q2F_vlo_021_cell007.1, root088_m3_q2F_vlo_021_cell007.2, root088_m3_q2F_vlo_021_cell008.1, root088_m3_q2F_vlo_021_cell008.2, root088_m3_q2F_vlo_021_cell009.1, root088_m3_q2F_vlo_021_cell009.2, Bool.true_and]

/-- Breakpoints of cells 220..229 of piece `vlo` (q = 2). -/
def q2F_vlo_022_b : List QF := [
  (3291, 25600), (33059, 256000), (4151, 32000), (33357, 256000),
  (16753, 128000), (6731, 51200), (8451, 64000), (33953, 256000),
  (17051, 128000), (34251, 256000), (43, 320)]

private theorem root088_m3_q2F_vlo_022_cell000 :
    qlt (3291, 25600) (33059, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3291, 25600) (33059, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell001 :
    qlt (33059, 256000) (4151, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33059, 256000) (4151, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell002 :
    qlt (4151, 32000) (33357, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4151, 32000) (33357, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell003 :
    qlt (33357, 256000) (16753, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33357, 256000) (16753, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell004 :
    qlt (16753, 128000) (6731, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16753, 128000) (6731, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell005 :
    qlt (6731, 51200) (8451, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6731, 51200) (8451, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell006 :
    qlt (8451, 64000) (33953, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8451, 64000) (33953, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell007 :
    qlt (33953, 256000) (17051, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33953, 256000) (17051, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell008 :
    qlt (17051, 128000) (34251, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17051, 128000) (34251, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_022_cell009 :
    qlt (34251, 256000) (43, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34251, 256000) (43, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_022 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_022_b = true := by
  simp only [q2F_vlo_022_b, cellsOK, root088_m3_q2F_vlo_022_cell000.1, root088_m3_q2F_vlo_022_cell000.2, root088_m3_q2F_vlo_022_cell001.1, root088_m3_q2F_vlo_022_cell001.2, root088_m3_q2F_vlo_022_cell002.1, root088_m3_q2F_vlo_022_cell002.2, root088_m3_q2F_vlo_022_cell003.1, root088_m3_q2F_vlo_022_cell003.2, root088_m3_q2F_vlo_022_cell004.1, root088_m3_q2F_vlo_022_cell004.2, root088_m3_q2F_vlo_022_cell005.1, root088_m3_q2F_vlo_022_cell005.2, root088_m3_q2F_vlo_022_cell006.1, root088_m3_q2F_vlo_022_cell006.2, root088_m3_q2F_vlo_022_cell007.1, root088_m3_q2F_vlo_022_cell007.2, root088_m3_q2F_vlo_022_cell008.1, root088_m3_q2F_vlo_022_cell008.2, root088_m3_q2F_vlo_022_cell009.1, root088_m3_q2F_vlo_022_cell009.2, Bool.true_and]

/-- Breakpoints of cells 230..239 of piece `vlo` (q = 2). -/
def q2F_vlo_023_b : List QF := [
  (43, 320), (34549, 256000), (17349, 128000), (34847, 256000),
  (8749, 64000), (7029, 51200), (17647, 128000), (35443, 256000),
  (4449, 32000), (35741, 256000), (3589, 25600)]

private theorem root088_m3_q2F_vlo_023_cell000 :
    qlt (43, 320) (34549, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (43, 320) (34549, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell001 :
    qlt (34549, 256000) (17349, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34549, 256000) (17349, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell002 :
    qlt (17349, 128000) (34847, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17349, 128000) (34847, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell003 :
    qlt (34847, 256000) (8749, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34847, 256000) (8749, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell004 :
    qlt (8749, 64000) (7029, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8749, 64000) (7029, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell005 :
    qlt (7029, 51200) (17647, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7029, 51200) (17647, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell006 :
    qlt (17647, 128000) (35443, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17647, 128000) (35443, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell007 :
    qlt (35443, 256000) (4449, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (35443, 256000) (4449, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell008 :
    qlt (4449, 32000) (35741, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4449, 32000) (35741, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_023_cell009 :
    qlt (35741, 256000) (3589, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (35741, 256000) (3589, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_023 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_023_b = true := by
  simp only [q2F_vlo_023_b, cellsOK, root088_m3_q2F_vlo_023_cell000.1, root088_m3_q2F_vlo_023_cell000.2, root088_m3_q2F_vlo_023_cell001.1, root088_m3_q2F_vlo_023_cell001.2, root088_m3_q2F_vlo_023_cell002.1, root088_m3_q2F_vlo_023_cell002.2, root088_m3_q2F_vlo_023_cell003.1, root088_m3_q2F_vlo_023_cell003.2, root088_m3_q2F_vlo_023_cell004.1, root088_m3_q2F_vlo_023_cell004.2, root088_m3_q2F_vlo_023_cell005.1, root088_m3_q2F_vlo_023_cell005.2, root088_m3_q2F_vlo_023_cell006.1, root088_m3_q2F_vlo_023_cell006.2, root088_m3_q2F_vlo_023_cell007.1, root088_m3_q2F_vlo_023_cell007.2, root088_m3_q2F_vlo_023_cell008.1, root088_m3_q2F_vlo_023_cell008.2, root088_m3_q2F_vlo_023_cell009.1, root088_m3_q2F_vlo_023_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
