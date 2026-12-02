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

/-- Breakpoints of cells 490..499 of piece `vhi` (q = 4). -/
def q4F_vhi_049_b : List QF := [
  (485, 512), (1213, 1280), (2427, 2560), (607, 640),
  (2429, 2560), (243, 256), (2431, 2560), (19, 20),
  (2433, 2560), (1217, 1280), (487, 512)]

private theorem root088_m3_q4F_vhi_049_cell000 :
    qlt (485, 512) (1213, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (485, 512) (1213, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell001 :
    qlt (1213, 1280) (2427, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1213, 1280) (2427, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell002 :
    qlt (2427, 2560) (607, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2427, 2560) (607, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell003 :
    qlt (607, 640) (2429, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (607, 640) (2429, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell004 :
    qlt (2429, 2560) (243, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2429, 2560) (243, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell005 :
    qlt (243, 256) (2431, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (243, 256) (2431, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell006 :
    qlt (2431, 2560) (19, 20) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2431, 2560) (19, 20)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell007 :
    qlt (19, 20) (2433, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (19, 20) (2433, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell008 :
    qlt (2433, 2560) (1217, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2433, 2560) (1217, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_049_cell009 :
    qlt (1217, 1280) (487, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1217, 1280) (487, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_049 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_049_b = true := by
  simp only [q4F_vhi_049_b, cellsOK, root088_m3_q4F_vhi_049_cell000.1, root088_m3_q4F_vhi_049_cell000.2, root088_m3_q4F_vhi_049_cell001.1, root088_m3_q4F_vhi_049_cell001.2, root088_m3_q4F_vhi_049_cell002.1, root088_m3_q4F_vhi_049_cell002.2, root088_m3_q4F_vhi_049_cell003.1, root088_m3_q4F_vhi_049_cell003.2, root088_m3_q4F_vhi_049_cell004.1, root088_m3_q4F_vhi_049_cell004.2, root088_m3_q4F_vhi_049_cell005.1, root088_m3_q4F_vhi_049_cell005.2, root088_m3_q4F_vhi_049_cell006.1, root088_m3_q4F_vhi_049_cell006.2, root088_m3_q4F_vhi_049_cell007.1, root088_m3_q4F_vhi_049_cell007.2, root088_m3_q4F_vhi_049_cell008.1, root088_m3_q4F_vhi_049_cell008.2, root088_m3_q4F_vhi_049_cell009.1, root088_m3_q4F_vhi_049_cell009.2, Bool.true_and]

/-- Breakpoints of cells 500..509 of piece `vhi` (q = 4). -/
def q4F_vhi_050_b : List QF := [
  (487, 512), (609, 640), (2437, 2560), (1219, 1280),
  (2439, 2560), (61, 64), (2441, 2560), (1221, 1280),
  (2443, 2560), (611, 640), (489, 512)]

private theorem root088_m3_q4F_vhi_050_cell000 :
    qlt (487, 512) (609, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (487, 512) (609, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell001 :
    qlt (609, 640) (2437, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (609, 640) (2437, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell002 :
    qlt (2437, 2560) (1219, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2437, 2560) (1219, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell003 :
    qlt (1219, 1280) (2439, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1219, 1280) (2439, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell004 :
    qlt (2439, 2560) (61, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2439, 2560) (61, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell005 :
    qlt (61, 64) (2441, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (61, 64) (2441, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell006 :
    qlt (2441, 2560) (1221, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2441, 2560) (1221, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell007 :
    qlt (1221, 1280) (2443, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1221, 1280) (2443, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell008 :
    qlt (2443, 2560) (611, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2443, 2560) (611, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_050_cell009 :
    qlt (611, 640) (489, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (611, 640) (489, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_050 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_050_b = true := by
  simp only [q4F_vhi_050_b, cellsOK, root088_m3_q4F_vhi_050_cell000.1, root088_m3_q4F_vhi_050_cell000.2, root088_m3_q4F_vhi_050_cell001.1, root088_m3_q4F_vhi_050_cell001.2, root088_m3_q4F_vhi_050_cell002.1, root088_m3_q4F_vhi_050_cell002.2, root088_m3_q4F_vhi_050_cell003.1, root088_m3_q4F_vhi_050_cell003.2, root088_m3_q4F_vhi_050_cell004.1, root088_m3_q4F_vhi_050_cell004.2, root088_m3_q4F_vhi_050_cell005.1, root088_m3_q4F_vhi_050_cell005.2, root088_m3_q4F_vhi_050_cell006.1, root088_m3_q4F_vhi_050_cell006.2, root088_m3_q4F_vhi_050_cell007.1, root088_m3_q4F_vhi_050_cell007.2, root088_m3_q4F_vhi_050_cell008.1, root088_m3_q4F_vhi_050_cell008.2, root088_m3_q4F_vhi_050_cell009.1, root088_m3_q4F_vhi_050_cell009.2, Bool.true_and]

/-- Breakpoints of cells 510..519 of piece `vhi` (q = 4). -/
def q4F_vhi_051_b : List QF := [
  (489, 512), (1223, 1280), (2447, 2560), (153, 160),
  (2449, 2560), (245, 256), (2451, 2560), (613, 640),
  (2453, 2560), (1227, 1280), (491, 512)]

private theorem root088_m3_q4F_vhi_051_cell000 :
    qlt (489, 512) (1223, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (489, 512) (1223, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell001 :
    qlt (1223, 1280) (2447, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1223, 1280) (2447, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell002 :
    qlt (2447, 2560) (153, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2447, 2560) (153, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell003 :
    qlt (153, 160) (2449, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (153, 160) (2449, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell004 :
    qlt (2449, 2560) (245, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2449, 2560) (245, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell005 :
    qlt (245, 256) (2451, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (245, 256) (2451, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell006 :
    qlt (2451, 2560) (613, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2451, 2560) (613, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell007 :
    qlt (613, 640) (2453, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (613, 640) (2453, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell008 :
    qlt (2453, 2560) (1227, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2453, 2560) (1227, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_051_cell009 :
    qlt (1227, 1280) (491, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1227, 1280) (491, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_051 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_051_b = true := by
  simp only [q4F_vhi_051_b, cellsOK, root088_m3_q4F_vhi_051_cell000.1, root088_m3_q4F_vhi_051_cell000.2, root088_m3_q4F_vhi_051_cell001.1, root088_m3_q4F_vhi_051_cell001.2, root088_m3_q4F_vhi_051_cell002.1, root088_m3_q4F_vhi_051_cell002.2, root088_m3_q4F_vhi_051_cell003.1, root088_m3_q4F_vhi_051_cell003.2, root088_m3_q4F_vhi_051_cell004.1, root088_m3_q4F_vhi_051_cell004.2, root088_m3_q4F_vhi_051_cell005.1, root088_m3_q4F_vhi_051_cell005.2, root088_m3_q4F_vhi_051_cell006.1, root088_m3_q4F_vhi_051_cell006.2, root088_m3_q4F_vhi_051_cell007.1, root088_m3_q4F_vhi_051_cell007.2, root088_m3_q4F_vhi_051_cell008.1, root088_m3_q4F_vhi_051_cell008.2, root088_m3_q4F_vhi_051_cell009.1, root088_m3_q4F_vhi_051_cell009.2, Bool.true_and]

/-- Breakpoints of cells 520..529 of piece `vhi` (q = 4). -/
def q4F_vhi_052_b : List QF := [
  (491, 512), (307, 320), (2457, 2560), (1229, 1280),
  (2459, 2560), (123, 128), (2461, 2560), (1231, 1280),
  (2463, 2560), (77, 80), (493, 512)]

private theorem root088_m3_q4F_vhi_052_cell000 :
    qlt (491, 512) (307, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (491, 512) (307, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell001 :
    qlt (307, 320) (2457, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (307, 320) (2457, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell002 :
    qlt (2457, 2560) (1229, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2457, 2560) (1229, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell003 :
    qlt (1229, 1280) (2459, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1229, 1280) (2459, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell004 :
    qlt (2459, 2560) (123, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2459, 2560) (123, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell005 :
    qlt (123, 128) (2461, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (123, 128) (2461, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell006 :
    qlt (2461, 2560) (1231, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2461, 2560) (1231, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell007 :
    qlt (1231, 1280) (2463, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1231, 1280) (2463, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell008 :
    qlt (2463, 2560) (77, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2463, 2560) (77, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_052_cell009 :
    qlt (77, 80) (493, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (77, 80) (493, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_052 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_052_b = true := by
  simp only [q4F_vhi_052_b, cellsOK, root088_m3_q4F_vhi_052_cell000.1, root088_m3_q4F_vhi_052_cell000.2, root088_m3_q4F_vhi_052_cell001.1, root088_m3_q4F_vhi_052_cell001.2, root088_m3_q4F_vhi_052_cell002.1, root088_m3_q4F_vhi_052_cell002.2, root088_m3_q4F_vhi_052_cell003.1, root088_m3_q4F_vhi_052_cell003.2, root088_m3_q4F_vhi_052_cell004.1, root088_m3_q4F_vhi_052_cell004.2, root088_m3_q4F_vhi_052_cell005.1, root088_m3_q4F_vhi_052_cell005.2, root088_m3_q4F_vhi_052_cell006.1, root088_m3_q4F_vhi_052_cell006.2, root088_m3_q4F_vhi_052_cell007.1, root088_m3_q4F_vhi_052_cell007.2, root088_m3_q4F_vhi_052_cell008.1, root088_m3_q4F_vhi_052_cell008.2, root088_m3_q4F_vhi_052_cell009.1, root088_m3_q4F_vhi_052_cell009.2, Bool.true_and]

/-- Breakpoints of cells 530..539 of piece `vhi` (q = 4). -/
def q4F_vhi_053_b : List QF := [
  (493, 512), (1233, 1280), (2467, 2560), (617, 640),
  (2469, 2560), (247, 256), (2471, 2560), (309, 320),
  (2473, 2560), (1237, 1280), (495, 512)]

private theorem root088_m3_q4F_vhi_053_cell000 :
    qlt (493, 512) (1233, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (493, 512) (1233, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell001 :
    qlt (1233, 1280) (2467, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1233, 1280) (2467, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell002 :
    qlt (2467, 2560) (617, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2467, 2560) (617, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell003 :
    qlt (617, 640) (2469, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (617, 640) (2469, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell004 :
    qlt (2469, 2560) (247, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2469, 2560) (247, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell005 :
    qlt (247, 256) (2471, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (247, 256) (2471, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell006 :
    qlt (2471, 2560) (309, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2471, 2560) (309, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell007 :
    qlt (309, 320) (2473, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (309, 320) (2473, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell008 :
    qlt (2473, 2560) (1237, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2473, 2560) (1237, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_053_cell009 :
    qlt (1237, 1280) (495, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1237, 1280) (495, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_053 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_053_b = true := by
  simp only [q4F_vhi_053_b, cellsOK, root088_m3_q4F_vhi_053_cell000.1, root088_m3_q4F_vhi_053_cell000.2, root088_m3_q4F_vhi_053_cell001.1, root088_m3_q4F_vhi_053_cell001.2, root088_m3_q4F_vhi_053_cell002.1, root088_m3_q4F_vhi_053_cell002.2, root088_m3_q4F_vhi_053_cell003.1, root088_m3_q4F_vhi_053_cell003.2, root088_m3_q4F_vhi_053_cell004.1, root088_m3_q4F_vhi_053_cell004.2, root088_m3_q4F_vhi_053_cell005.1, root088_m3_q4F_vhi_053_cell005.2, root088_m3_q4F_vhi_053_cell006.1, root088_m3_q4F_vhi_053_cell006.2, root088_m3_q4F_vhi_053_cell007.1, root088_m3_q4F_vhi_053_cell007.2, root088_m3_q4F_vhi_053_cell008.1, root088_m3_q4F_vhi_053_cell008.2, root088_m3_q4F_vhi_053_cell009.1, root088_m3_q4F_vhi_053_cell009.2, Bool.true_and]

/-- Breakpoints of cells 540..549 of piece `vhi` (q = 4). -/
def q4F_vhi_054_b : List QF := [
  (495, 512), (619, 640), (2477, 2560), (1239, 1280),
  (2479, 2560), (31, 32), (2481, 2560), (1241, 1280),
  (2483, 2560), (621, 640), (497, 512)]

private theorem root088_m3_q4F_vhi_054_cell000 :
    qlt (495, 512) (619, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (495, 512) (619, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell001 :
    qlt (619, 640) (2477, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (619, 640) (2477, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell002 :
    qlt (2477, 2560) (1239, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2477, 2560) (1239, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell003 :
    qlt (1239, 1280) (2479, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1239, 1280) (2479, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell004 :
    qlt (2479, 2560) (31, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2479, 2560) (31, 32)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell005 :
    qlt (31, 32) (2481, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (31, 32) (2481, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell006 :
    qlt (2481, 2560) (1241, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2481, 2560) (1241, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell007 :
    qlt (1241, 1280) (2483, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1241, 1280) (2483, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell008 :
    qlt (2483, 2560) (621, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2483, 2560) (621, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_054_cell009 :
    qlt (621, 640) (497, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (621, 640) (497, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_054 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_054_b = true := by
  simp only [q4F_vhi_054_b, cellsOK, root088_m3_q4F_vhi_054_cell000.1, root088_m3_q4F_vhi_054_cell000.2, root088_m3_q4F_vhi_054_cell001.1, root088_m3_q4F_vhi_054_cell001.2, root088_m3_q4F_vhi_054_cell002.1, root088_m3_q4F_vhi_054_cell002.2, root088_m3_q4F_vhi_054_cell003.1, root088_m3_q4F_vhi_054_cell003.2, root088_m3_q4F_vhi_054_cell004.1, root088_m3_q4F_vhi_054_cell004.2, root088_m3_q4F_vhi_054_cell005.1, root088_m3_q4F_vhi_054_cell005.2, root088_m3_q4F_vhi_054_cell006.1, root088_m3_q4F_vhi_054_cell006.2, root088_m3_q4F_vhi_054_cell007.1, root088_m3_q4F_vhi_054_cell007.2, root088_m3_q4F_vhi_054_cell008.1, root088_m3_q4F_vhi_054_cell008.2, root088_m3_q4F_vhi_054_cell009.1, root088_m3_q4F_vhi_054_cell009.2, Bool.true_and]

/-- Breakpoints of cells 550..559 of piece `vhi` (q = 4). -/
def q4F_vhi_055_b : List QF := [
  (497, 512), (1243, 1280), (2487, 2560), (311, 320),
  (2489, 2560), (249, 256), (2491, 2560), (623, 640),
  (2493, 2560), (1247, 1280), (499, 512)]

private theorem root088_m3_q4F_vhi_055_cell000 :
    qlt (497, 512) (1243, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (497, 512) (1243, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell001 :
    qlt (1243, 1280) (2487, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1243, 1280) (2487, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell002 :
    qlt (2487, 2560) (311, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2487, 2560) (311, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell003 :
    qlt (311, 320) (2489, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (311, 320) (2489, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell004 :
    qlt (2489, 2560) (249, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2489, 2560) (249, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell005 :
    qlt (249, 256) (2491, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (249, 256) (2491, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell006 :
    qlt (2491, 2560) (623, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2491, 2560) (623, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell007 :
    qlt (623, 640) (2493, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (623, 640) (2493, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell008 :
    qlt (2493, 2560) (1247, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2493, 2560) (1247, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_055_cell009 :
    qlt (1247, 1280) (499, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1247, 1280) (499, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_055 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_055_b = true := by
  simp only [q4F_vhi_055_b, cellsOK, root088_m3_q4F_vhi_055_cell000.1, root088_m3_q4F_vhi_055_cell000.2, root088_m3_q4F_vhi_055_cell001.1, root088_m3_q4F_vhi_055_cell001.2, root088_m3_q4F_vhi_055_cell002.1, root088_m3_q4F_vhi_055_cell002.2, root088_m3_q4F_vhi_055_cell003.1, root088_m3_q4F_vhi_055_cell003.2, root088_m3_q4F_vhi_055_cell004.1, root088_m3_q4F_vhi_055_cell004.2, root088_m3_q4F_vhi_055_cell005.1, root088_m3_q4F_vhi_055_cell005.2, root088_m3_q4F_vhi_055_cell006.1, root088_m3_q4F_vhi_055_cell006.2, root088_m3_q4F_vhi_055_cell007.1, root088_m3_q4F_vhi_055_cell007.2, root088_m3_q4F_vhi_055_cell008.1, root088_m3_q4F_vhi_055_cell008.2, root088_m3_q4F_vhi_055_cell009.1, root088_m3_q4F_vhi_055_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
