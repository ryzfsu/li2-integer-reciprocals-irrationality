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

/-- Breakpoints of cells 630..639 of piece `vhi` (q = 4). -/
def q4F_vhi_063_b : List QF := [
  (2541, 2560), (5083, 5120), (1271, 1280), (1017, 1024),
  (2543, 2560), (5087, 5120), (159, 160), (5089, 5120),
  (509, 512), (5091, 5120), (1273, 1280)]

private theorem root088_m3_q4F_vhi_063_cell000 :
    qlt (2541, 2560) (5083, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2541, 2560) (5083, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell001 :
    qlt (5083, 5120) (1271, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5083, 5120) (1271, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell002 :
    qlt (1271, 1280) (1017, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1271, 1280) (1017, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell003 :
    qlt (1017, 1024) (2543, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1017, 1024) (2543, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell004 :
    qlt (2543, 2560) (5087, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2543, 2560) (5087, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell005 :
    qlt (5087, 5120) (159, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5087, 5120) (159, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell006 :
    qlt (159, 160) (5089, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (159, 160) (5089, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell007 :
    qlt (5089, 5120) (509, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5089, 5120) (509, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell008 :
    qlt (509, 512) (5091, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (509, 512) (5091, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_063_cell009 :
    qlt (5091, 5120) (1273, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5091, 5120) (1273, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_063 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_063_b = true := by
  simp only [q4F_vhi_063_b, cellsOK, root088_m3_q4F_vhi_063_cell000.1, root088_m3_q4F_vhi_063_cell000.2, root088_m3_q4F_vhi_063_cell001.1, root088_m3_q4F_vhi_063_cell001.2, root088_m3_q4F_vhi_063_cell002.1, root088_m3_q4F_vhi_063_cell002.2, root088_m3_q4F_vhi_063_cell003.1, root088_m3_q4F_vhi_063_cell003.2, root088_m3_q4F_vhi_063_cell004.1, root088_m3_q4F_vhi_063_cell004.2, root088_m3_q4F_vhi_063_cell005.1, root088_m3_q4F_vhi_063_cell005.2, root088_m3_q4F_vhi_063_cell006.1, root088_m3_q4F_vhi_063_cell006.2, root088_m3_q4F_vhi_063_cell007.1, root088_m3_q4F_vhi_063_cell007.2, root088_m3_q4F_vhi_063_cell008.1, root088_m3_q4F_vhi_063_cell008.2, root088_m3_q4F_vhi_063_cell009.1, root088_m3_q4F_vhi_063_cell009.2, Bool.true_and]

/-- Breakpoints of cells 640..649 of piece `vhi` (q = 4). -/
def q4F_vhi_064_b : List QF := [
  (1273, 1280), (5093, 5120), (2547, 2560), (1019, 1024),
  (637, 640), (5097, 5120), (2549, 2560), (5099, 5120),
  (255, 256), (5101, 5120), (2551, 2560)]

private theorem root088_m3_q4F_vhi_064_cell000 :
    qlt (1273, 1280) (5093, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1273, 1280) (5093, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell001 :
    qlt (5093, 5120) (2547, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5093, 5120) (2547, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell002 :
    qlt (2547, 2560) (1019, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2547, 2560) (1019, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell003 :
    qlt (1019, 1024) (637, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1019, 1024) (637, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell004 :
    qlt (637, 640) (5097, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (637, 640) (5097, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell005 :
    qlt (5097, 5120) (2549, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5097, 5120) (2549, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell006 :
    qlt (2549, 2560) (5099, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2549, 2560) (5099, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell007 :
    qlt (5099, 5120) (255, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5099, 5120) (255, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell008 :
    qlt (255, 256) (5101, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (255, 256) (5101, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_064_cell009 :
    qlt (5101, 5120) (2551, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5101, 5120) (2551, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_064 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_064_b = true := by
  simp only [q4F_vhi_064_b, cellsOK, root088_m3_q4F_vhi_064_cell000.1, root088_m3_q4F_vhi_064_cell000.2, root088_m3_q4F_vhi_064_cell001.1, root088_m3_q4F_vhi_064_cell001.2, root088_m3_q4F_vhi_064_cell002.1, root088_m3_q4F_vhi_064_cell002.2, root088_m3_q4F_vhi_064_cell003.1, root088_m3_q4F_vhi_064_cell003.2, root088_m3_q4F_vhi_064_cell004.1, root088_m3_q4F_vhi_064_cell004.2, root088_m3_q4F_vhi_064_cell005.1, root088_m3_q4F_vhi_064_cell005.2, root088_m3_q4F_vhi_064_cell006.1, root088_m3_q4F_vhi_064_cell006.2, root088_m3_q4F_vhi_064_cell007.1, root088_m3_q4F_vhi_064_cell007.2, root088_m3_q4F_vhi_064_cell008.1, root088_m3_q4F_vhi_064_cell008.2, root088_m3_q4F_vhi_064_cell009.1, root088_m3_q4F_vhi_064_cell009.2, Bool.true_and]

/-- Breakpoints of cells 650..659 of piece `vhi` (q = 4). -/
def q4F_vhi_065_b : List QF := [
  (2551, 2560), (5103, 5120), (319, 320), (1021, 1024),
  (2553, 2560), (5107, 5120), (2043, 2048), (1277, 1280),
  (10217, 10240), (5109, 5120), (10219, 10240)]

private theorem root088_m3_q4F_vhi_065_cell000 :
    qlt (2551, 2560) (5103, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2551, 2560) (5103, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell001 :
    qlt (5103, 5120) (319, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5103, 5120) (319, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell002 :
    qlt (319, 320) (1021, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (319, 320) (1021, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell003 :
    qlt (1021, 1024) (2553, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1021, 1024) (2553, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell004 :
    qlt (2553, 2560) (5107, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2553, 2560) (5107, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell005 :
    qlt (5107, 5120) (2043, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5107, 5120) (2043, 2048)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell006 :
    qlt (2043, 2048) (1277, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2043, 2048) (1277, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell007 :
    qlt (1277, 1280) (10217, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1277, 1280) (10217, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell008 :
    qlt (10217, 10240) (5109, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10217, 10240) (5109, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_065_cell009 :
    qlt (5109, 5120) (10219, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5109, 5120) (10219, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_065 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_065_b = true := by
  simp only [q4F_vhi_065_b, cellsOK, root088_m3_q4F_vhi_065_cell000.1, root088_m3_q4F_vhi_065_cell000.2, root088_m3_q4F_vhi_065_cell001.1, root088_m3_q4F_vhi_065_cell001.2, root088_m3_q4F_vhi_065_cell002.1, root088_m3_q4F_vhi_065_cell002.2, root088_m3_q4F_vhi_065_cell003.1, root088_m3_q4F_vhi_065_cell003.2, root088_m3_q4F_vhi_065_cell004.1, root088_m3_q4F_vhi_065_cell004.2, root088_m3_q4F_vhi_065_cell005.1, root088_m3_q4F_vhi_065_cell005.2, root088_m3_q4F_vhi_065_cell006.1, root088_m3_q4F_vhi_065_cell006.2, root088_m3_q4F_vhi_065_cell007.1, root088_m3_q4F_vhi_065_cell007.2, root088_m3_q4F_vhi_065_cell008.1, root088_m3_q4F_vhi_065_cell008.2, root088_m3_q4F_vhi_065_cell009.1, root088_m3_q4F_vhi_065_cell009.2, Bool.true_and]

/-- Breakpoints of cells 660..669 of piece `vhi` (q = 4). -/
def q4F_vhi_066_b : List QF := [
  (10219, 10240), (511, 512), (10221, 10240), (5111, 5120),
  (10223, 10240), (20447, 20480), (639, 640), (20449, 20480),
  (2045, 2048), (20451, 20480), (5113, 5120)]

private theorem root088_m3_q4F_vhi_066_cell000 :
    qlt (10219, 10240) (511, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10219, 10240) (511, 512)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell001 :
    qlt (511, 512) (10221, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (511, 512) (10221, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell002 :
    qlt (10221, 10240) (5111, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10221, 10240) (5111, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell003 :
    qlt (5111, 5120) (10223, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5111, 5120) (10223, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell004 :
    qlt (10223, 10240) (20447, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10223, 10240) (20447, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell005 :
    qlt (20447, 20480) (639, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20447, 20480) (639, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell006 :
    qlt (639, 640) (20449, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (639, 640) (20449, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell007 :
    qlt (20449, 20480) (2045, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20449, 20480) (2045, 2048)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell008 :
    qlt (2045, 2048) (20451, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2045, 2048) (20451, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_066_cell009 :
    qlt (20451, 20480) (5113, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20451, 20480) (5113, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_066 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_066_b = true := by
  simp only [q4F_vhi_066_b, cellsOK, root088_m3_q4F_vhi_066_cell000.1, root088_m3_q4F_vhi_066_cell000.2, root088_m3_q4F_vhi_066_cell001.1, root088_m3_q4F_vhi_066_cell001.2, root088_m3_q4F_vhi_066_cell002.1, root088_m3_q4F_vhi_066_cell002.2, root088_m3_q4F_vhi_066_cell003.1, root088_m3_q4F_vhi_066_cell003.2, root088_m3_q4F_vhi_066_cell004.1, root088_m3_q4F_vhi_066_cell004.2, root088_m3_q4F_vhi_066_cell005.1, root088_m3_q4F_vhi_066_cell005.2, root088_m3_q4F_vhi_066_cell006.1, root088_m3_q4F_vhi_066_cell006.2, root088_m3_q4F_vhi_066_cell007.1, root088_m3_q4F_vhi_066_cell007.2, root088_m3_q4F_vhi_066_cell008.1, root088_m3_q4F_vhi_066_cell008.2, root088_m3_q4F_vhi_066_cell009.1, root088_m3_q4F_vhi_066_cell009.2, Bool.true_and]

/-- Breakpoints of cells 670..679 of piece `vhi` (q = 4). -/
def q4F_vhi_067_b : List QF := [
  (5113, 5120), (20453, 20480), (10227, 10240), (4091, 4096),
  (2557, 2560), (10229, 10240), (1023, 1024), (10231, 10240),
  (1279, 1280), (10233, 10240), (5117, 5120)]

private theorem root088_m3_q4F_vhi_067_cell000 :
    qlt (5113, 5120) (20453, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5113, 5120) (20453, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell001 :
    qlt (20453, 20480) (10227, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20453, 20480) (10227, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell002 :
    qlt (10227, 10240) (4091, 4096) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10227, 10240) (4091, 4096)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell003 :
    qlt (4091, 4096) (2557, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (4091, 4096) (2557, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell004 :
    qlt (2557, 2560) (10229, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2557, 2560) (10229, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell005 :
    qlt (10229, 10240) (1023, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10229, 10240) (1023, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell006 :
    qlt (1023, 1024) (10231, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1023, 1024) (10231, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell007 :
    qlt (10231, 10240) (1279, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10231, 10240) (1279, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell008 :
    qlt (1279, 1280) (10233, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (1279, 1280) (10233, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_067_cell009 :
    qlt (10233, 10240) (5117, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10233, 10240) (5117, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_067 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_067_b = true := by
  simp only [q4F_vhi_067_b, cellsOK, root088_m3_q4F_vhi_067_cell000.1, root088_m3_q4F_vhi_067_cell000.2, root088_m3_q4F_vhi_067_cell001.1, root088_m3_q4F_vhi_067_cell001.2, root088_m3_q4F_vhi_067_cell002.1, root088_m3_q4F_vhi_067_cell002.2, root088_m3_q4F_vhi_067_cell003.1, root088_m3_q4F_vhi_067_cell003.2, root088_m3_q4F_vhi_067_cell004.1, root088_m3_q4F_vhi_067_cell004.2, root088_m3_q4F_vhi_067_cell005.1, root088_m3_q4F_vhi_067_cell005.2, root088_m3_q4F_vhi_067_cell006.1, root088_m3_q4F_vhi_067_cell006.2, root088_m3_q4F_vhi_067_cell007.1, root088_m3_q4F_vhi_067_cell007.2, root088_m3_q4F_vhi_067_cell008.1, root088_m3_q4F_vhi_067_cell008.2, root088_m3_q4F_vhi_067_cell009.1, root088_m3_q4F_vhi_067_cell009.2, Bool.true_and]

/-- Breakpoints of cells 680..689 of piece `vhi` (q = 4). -/
def q4F_vhi_068_b : List QF := [
  (5117, 5120), (2047, 2048), (20471, 20480), (2559, 2560),
  (20473, 20480), (10237, 10240), (4095, 4096), (5119, 5120),
  (20477, 20480), (10239, 10240), (20479, 20480)]

private theorem root088_m3_q4F_vhi_068_cell000 :
    qlt (5117, 5120) (2047, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5117, 5120) (2047, 2048)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell001 :
    qlt (2047, 2048) (20471, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2047, 2048) (20471, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell002 :
    qlt (20471, 20480) (2559, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20471, 20480) (2559, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell003 :
    qlt (2559, 2560) (20473, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (2559, 2560) (20473, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell004 :
    qlt (20473, 20480) (10237, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20473, 20480) (10237, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell005 :
    qlt (10237, 10240) (4095, 4096) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10237, 10240) (4095, 4096)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell006 :
    qlt (4095, 4096) (5119, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (4095, 4096) (5119, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell007 :
    qlt (5119, 5120) (20477, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (5119, 5120) (20477, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell008 :
    qlt (20477, 20480) (10239, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20477, 20480) (10239, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_068_cell009 :
    qlt (10239, 10240) (20479, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (10239, 10240) (20479, 20480)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_068 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_068_b = true := by
  simp only [q4F_vhi_068_b, cellsOK, root088_m3_q4F_vhi_068_cell000.1, root088_m3_q4F_vhi_068_cell000.2, root088_m3_q4F_vhi_068_cell001.1, root088_m3_q4F_vhi_068_cell001.2, root088_m3_q4F_vhi_068_cell002.1, root088_m3_q4F_vhi_068_cell002.2, root088_m3_q4F_vhi_068_cell003.1, root088_m3_q4F_vhi_068_cell003.2, root088_m3_q4F_vhi_068_cell004.1, root088_m3_q4F_vhi_068_cell004.2, root088_m3_q4F_vhi_068_cell005.1, root088_m3_q4F_vhi_068_cell005.2, root088_m3_q4F_vhi_068_cell006.1, root088_m3_q4F_vhi_068_cell006.2, root088_m3_q4F_vhi_068_cell007.1, root088_m3_q4F_vhi_068_cell007.2, root088_m3_q4F_vhi_068_cell008.1, root088_m3_q4F_vhi_068_cell008.2, root088_m3_q4F_vhi_068_cell009.1, root088_m3_q4F_vhi_068_cell009.2, Bool.true_and]

/-- Breakpoints of cells 690..691 of piece `vhi` (q = 4). -/
def q4F_vhi_069_b : List QF := [
  (20479, 20480), (40959, 40960), (1, 1)]

private theorem root088_m3_q4F_vhi_069_cell000 :
    qlt (20479, 20480) (40959, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (20479, 20480) (40959, 40960)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_069_cell001 :
    qlt (40959, 40960) (1, 1) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (40959, 40960) (1, 1)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 2 cells, about 454 transcendental evaluations (field mode). -/
theorem q4F_vhi_069 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_069_b = true := by
  simp only [q4F_vhi_069_b, cellsOK, root088_m3_q4F_vhi_069_cell000.1, root088_m3_q4F_vhi_069_cell000.2, root088_m3_q4F_vhi_069_cell001.1, root088_m3_q4F_vhi_069_cell001.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
