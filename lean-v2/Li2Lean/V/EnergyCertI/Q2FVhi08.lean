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

/-- Breakpoints of cells 480..489 of piece `vhi` (q = 2). -/
def q2F_vhi_048_b : List QF := [
  (601, 640), (481, 512), (1203, 1280), (2407, 2560),
  (301, 320), (2409, 2560), (241, 256), (2411, 2560),
  (603, 640), (2413, 2560), (1207, 1280)]

private theorem root088_m3_q2F_vhi_048_cell000 :
    qlt (601, 640) (481, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (601, 640) (481, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell001 :
    qlt (481, 512) (1203, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (481, 512) (1203, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell002 :
    qlt (1203, 1280) (2407, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1203, 1280) (2407, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell003 :
    qlt (2407, 2560) (301, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2407, 2560) (301, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell004 :
    qlt (301, 320) (2409, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (301, 320) (2409, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell005 :
    qlt (2409, 2560) (241, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2409, 2560) (241, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell006 :
    qlt (241, 256) (2411, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (241, 256) (2411, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell007 :
    qlt (2411, 2560) (603, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2411, 2560) (603, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell008 :
    qlt (603, 640) (2413, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (603, 640) (2413, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_048_cell009 :
    qlt (2413, 2560) (1207, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2413, 2560) (1207, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_048 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_048_b = true := by
  simp only [q2F_vhi_048_b, cellsOK, root088_m3_q2F_vhi_048_cell000.1, root088_m3_q2F_vhi_048_cell000.2, root088_m3_q2F_vhi_048_cell001.1, root088_m3_q2F_vhi_048_cell001.2, root088_m3_q2F_vhi_048_cell002.1, root088_m3_q2F_vhi_048_cell002.2, root088_m3_q2F_vhi_048_cell003.1, root088_m3_q2F_vhi_048_cell003.2, root088_m3_q2F_vhi_048_cell004.1, root088_m3_q2F_vhi_048_cell004.2, root088_m3_q2F_vhi_048_cell005.1, root088_m3_q2F_vhi_048_cell005.2, root088_m3_q2F_vhi_048_cell006.1, root088_m3_q2F_vhi_048_cell006.2, root088_m3_q2F_vhi_048_cell007.1, root088_m3_q2F_vhi_048_cell007.2, root088_m3_q2F_vhi_048_cell008.1, root088_m3_q2F_vhi_048_cell008.2, root088_m3_q2F_vhi_048_cell009.1, root088_m3_q2F_vhi_048_cell009.2, Bool.true_and]

/-- Breakpoints of cells 490..499 of piece `vhi` (q = 2). -/
def q2F_vhi_049_b : List QF := [
  (1207, 1280), (483, 512), (151, 160), (2417, 2560),
  (1209, 1280), (2419, 2560), (121, 128), (2421, 2560),
  (1211, 1280), (2423, 2560), (303, 320)]

private theorem root088_m3_q2F_vhi_049_cell000 :
    qlt (1207, 1280) (483, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1207, 1280) (483, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell001 :
    qlt (483, 512) (151, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (483, 512) (151, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell002 :
    qlt (151, 160) (2417, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (151, 160) (2417, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell003 :
    qlt (2417, 2560) (1209, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2417, 2560) (1209, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell004 :
    qlt (1209, 1280) (2419, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1209, 1280) (2419, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell005 :
    qlt (2419, 2560) (121, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2419, 2560) (121, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell006 :
    qlt (121, 128) (2421, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (121, 128) (2421, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell007 :
    qlt (2421, 2560) (1211, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2421, 2560) (1211, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell008 :
    qlt (1211, 1280) (2423, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1211, 1280) (2423, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_049_cell009 :
    qlt (2423, 2560) (303, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2423, 2560) (303, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_049 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_049_b = true := by
  simp only [q2F_vhi_049_b, cellsOK, root088_m3_q2F_vhi_049_cell000.1, root088_m3_q2F_vhi_049_cell000.2, root088_m3_q2F_vhi_049_cell001.1, root088_m3_q2F_vhi_049_cell001.2, root088_m3_q2F_vhi_049_cell002.1, root088_m3_q2F_vhi_049_cell002.2, root088_m3_q2F_vhi_049_cell003.1, root088_m3_q2F_vhi_049_cell003.2, root088_m3_q2F_vhi_049_cell004.1, root088_m3_q2F_vhi_049_cell004.2, root088_m3_q2F_vhi_049_cell005.1, root088_m3_q2F_vhi_049_cell005.2, root088_m3_q2F_vhi_049_cell006.1, root088_m3_q2F_vhi_049_cell006.2, root088_m3_q2F_vhi_049_cell007.1, root088_m3_q2F_vhi_049_cell007.2, root088_m3_q2F_vhi_049_cell008.1, root088_m3_q2F_vhi_049_cell008.2, root088_m3_q2F_vhi_049_cell009.1, root088_m3_q2F_vhi_049_cell009.2, Bool.true_and]

/-- Breakpoints of cells 500..509 of piece `vhi` (q = 2). -/
def q2F_vhi_050_b : List QF := [
  (303, 320), (485, 512), (1213, 1280), (2427, 2560),
  (607, 640), (2429, 2560), (243, 256), (2431, 2560),
  (19, 20), (2433, 2560), (1217, 1280)]

private theorem root088_m3_q2F_vhi_050_cell000 :
    qlt (303, 320) (485, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (303, 320) (485, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell001 :
    qlt (485, 512) (1213, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (485, 512) (1213, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell002 :
    qlt (1213, 1280) (2427, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1213, 1280) (2427, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell003 :
    qlt (2427, 2560) (607, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2427, 2560) (607, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell004 :
    qlt (607, 640) (2429, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (607, 640) (2429, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell005 :
    qlt (2429, 2560) (243, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2429, 2560) (243, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell006 :
    qlt (243, 256) (2431, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (243, 256) (2431, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell007 :
    qlt (2431, 2560) (19, 20) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2431, 2560) (19, 20)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell008 :
    qlt (19, 20) (2433, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (19, 20) (2433, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_050_cell009 :
    qlt (2433, 2560) (1217, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2433, 2560) (1217, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_050 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_050_b = true := by
  simp only [q2F_vhi_050_b, cellsOK, root088_m3_q2F_vhi_050_cell000.1, root088_m3_q2F_vhi_050_cell000.2, root088_m3_q2F_vhi_050_cell001.1, root088_m3_q2F_vhi_050_cell001.2, root088_m3_q2F_vhi_050_cell002.1, root088_m3_q2F_vhi_050_cell002.2, root088_m3_q2F_vhi_050_cell003.1, root088_m3_q2F_vhi_050_cell003.2, root088_m3_q2F_vhi_050_cell004.1, root088_m3_q2F_vhi_050_cell004.2, root088_m3_q2F_vhi_050_cell005.1, root088_m3_q2F_vhi_050_cell005.2, root088_m3_q2F_vhi_050_cell006.1, root088_m3_q2F_vhi_050_cell006.2, root088_m3_q2F_vhi_050_cell007.1, root088_m3_q2F_vhi_050_cell007.2, root088_m3_q2F_vhi_050_cell008.1, root088_m3_q2F_vhi_050_cell008.2, root088_m3_q2F_vhi_050_cell009.1, root088_m3_q2F_vhi_050_cell009.2, Bool.true_and]

/-- Breakpoints of cells 510..519 of piece `vhi` (q = 2). -/
def q2F_vhi_051_b : List QF := [
  (1217, 1280), (487, 512), (609, 640), (2437, 2560),
  (1219, 1280), (2439, 2560), (61, 64), (2441, 2560),
  (1221, 1280), (2443, 2560), (611, 640)]

private theorem root088_m3_q2F_vhi_051_cell000 :
    qlt (1217, 1280) (487, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1217, 1280) (487, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell001 :
    qlt (487, 512) (609, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (487, 512) (609, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell002 :
    qlt (609, 640) (2437, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (609, 640) (2437, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell003 :
    qlt (2437, 2560) (1219, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2437, 2560) (1219, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell004 :
    qlt (1219, 1280) (2439, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1219, 1280) (2439, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell005 :
    qlt (2439, 2560) (61, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2439, 2560) (61, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell006 :
    qlt (61, 64) (2441, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (61, 64) (2441, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell007 :
    qlt (2441, 2560) (1221, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2441, 2560) (1221, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell008 :
    qlt (1221, 1280) (2443, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1221, 1280) (2443, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_051_cell009 :
    qlt (2443, 2560) (611, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2443, 2560) (611, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_051 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_051_b = true := by
  simp only [q2F_vhi_051_b, cellsOK, root088_m3_q2F_vhi_051_cell000.1, root088_m3_q2F_vhi_051_cell000.2, root088_m3_q2F_vhi_051_cell001.1, root088_m3_q2F_vhi_051_cell001.2, root088_m3_q2F_vhi_051_cell002.1, root088_m3_q2F_vhi_051_cell002.2, root088_m3_q2F_vhi_051_cell003.1, root088_m3_q2F_vhi_051_cell003.2, root088_m3_q2F_vhi_051_cell004.1, root088_m3_q2F_vhi_051_cell004.2, root088_m3_q2F_vhi_051_cell005.1, root088_m3_q2F_vhi_051_cell005.2, root088_m3_q2F_vhi_051_cell006.1, root088_m3_q2F_vhi_051_cell006.2, root088_m3_q2F_vhi_051_cell007.1, root088_m3_q2F_vhi_051_cell007.2, root088_m3_q2F_vhi_051_cell008.1, root088_m3_q2F_vhi_051_cell008.2, root088_m3_q2F_vhi_051_cell009.1, root088_m3_q2F_vhi_051_cell009.2, Bool.true_and]

/-- Breakpoints of cells 520..529 of piece `vhi` (q = 2). -/
def q2F_vhi_052_b : List QF := [
  (611, 640), (489, 512), (1223, 1280), (2447, 2560),
  (153, 160), (2449, 2560), (245, 256), (2451, 2560),
  (613, 640), (2453, 2560), (1227, 1280)]

private theorem root088_m3_q2F_vhi_052_cell000 :
    qlt (611, 640) (489, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (611, 640) (489, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell001 :
    qlt (489, 512) (1223, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (489, 512) (1223, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell002 :
    qlt (1223, 1280) (2447, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1223, 1280) (2447, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell003 :
    qlt (2447, 2560) (153, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2447, 2560) (153, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell004 :
    qlt (153, 160) (2449, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (153, 160) (2449, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell005 :
    qlt (2449, 2560) (245, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2449, 2560) (245, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell006 :
    qlt (245, 256) (2451, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (245, 256) (2451, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell007 :
    qlt (2451, 2560) (613, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2451, 2560) (613, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell008 :
    qlt (613, 640) (2453, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (613, 640) (2453, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_052_cell009 :
    qlt (2453, 2560) (1227, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2453, 2560) (1227, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_052 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_052_b = true := by
  simp only [q2F_vhi_052_b, cellsOK, root088_m3_q2F_vhi_052_cell000.1, root088_m3_q2F_vhi_052_cell000.2, root088_m3_q2F_vhi_052_cell001.1, root088_m3_q2F_vhi_052_cell001.2, root088_m3_q2F_vhi_052_cell002.1, root088_m3_q2F_vhi_052_cell002.2, root088_m3_q2F_vhi_052_cell003.1, root088_m3_q2F_vhi_052_cell003.2, root088_m3_q2F_vhi_052_cell004.1, root088_m3_q2F_vhi_052_cell004.2, root088_m3_q2F_vhi_052_cell005.1, root088_m3_q2F_vhi_052_cell005.2, root088_m3_q2F_vhi_052_cell006.1, root088_m3_q2F_vhi_052_cell006.2, root088_m3_q2F_vhi_052_cell007.1, root088_m3_q2F_vhi_052_cell007.2, root088_m3_q2F_vhi_052_cell008.1, root088_m3_q2F_vhi_052_cell008.2, root088_m3_q2F_vhi_052_cell009.1, root088_m3_q2F_vhi_052_cell009.2, Bool.true_and]

/-- Breakpoints of cells 530..539 of piece `vhi` (q = 2). -/
def q2F_vhi_053_b : List QF := [
  (1227, 1280), (491, 512), (307, 320), (2457, 2560),
  (1229, 1280), (2459, 2560), (123, 128), (2461, 2560),
  (1231, 1280), (2463, 2560), (77, 80)]

private theorem root088_m3_q2F_vhi_053_cell000 :
    qlt (1227, 1280) (491, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1227, 1280) (491, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell001 :
    qlt (491, 512) (307, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (491, 512) (307, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell002 :
    qlt (307, 320) (2457, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (307, 320) (2457, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell003 :
    qlt (2457, 2560) (1229, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2457, 2560) (1229, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell004 :
    qlt (1229, 1280) (2459, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1229, 1280) (2459, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell005 :
    qlt (2459, 2560) (123, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2459, 2560) (123, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell006 :
    qlt (123, 128) (2461, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (123, 128) (2461, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell007 :
    qlt (2461, 2560) (1231, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2461, 2560) (1231, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell008 :
    qlt (1231, 1280) (2463, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1231, 1280) (2463, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_053_cell009 :
    qlt (2463, 2560) (77, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2463, 2560) (77, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_053 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_053_b = true := by
  simp only [q2F_vhi_053_b, cellsOK, root088_m3_q2F_vhi_053_cell000.1, root088_m3_q2F_vhi_053_cell000.2, root088_m3_q2F_vhi_053_cell001.1, root088_m3_q2F_vhi_053_cell001.2, root088_m3_q2F_vhi_053_cell002.1, root088_m3_q2F_vhi_053_cell002.2, root088_m3_q2F_vhi_053_cell003.1, root088_m3_q2F_vhi_053_cell003.2, root088_m3_q2F_vhi_053_cell004.1, root088_m3_q2F_vhi_053_cell004.2, root088_m3_q2F_vhi_053_cell005.1, root088_m3_q2F_vhi_053_cell005.2, root088_m3_q2F_vhi_053_cell006.1, root088_m3_q2F_vhi_053_cell006.2, root088_m3_q2F_vhi_053_cell007.1, root088_m3_q2F_vhi_053_cell007.2, root088_m3_q2F_vhi_053_cell008.1, root088_m3_q2F_vhi_053_cell008.2, root088_m3_q2F_vhi_053_cell009.1, root088_m3_q2F_vhi_053_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
