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

/-- Breakpoints of cells 756..767 of piece `zneg` (q = 4). -/
def q4F_zneg_063_b : List QF := [
  (-8937, 5120), (-223, 128), (-8903, 5120), (-4443, 2560),
  (-8869, 5120), (-2213, 1280), (-1767, 1024), (-4409, 2560),
  (-8801, 5120), (-549, 320), (-8767, 5120), (-875, 512),
  (-8733, 5120)]

private theorem root088_m3_q4F_zneg_063_cell000 :
    qlt (-8937, 5120) (-223, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8937, 5120) (-223, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell001 :
    qlt (-223, 128) (-8903, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-223, 128) (-8903, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell002 :
    qlt (-8903, 5120) (-4443, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8903, 5120) (-4443, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell003 :
    qlt (-4443, 2560) (-8869, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4443, 2560) (-8869, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell004 :
    qlt (-8869, 5120) (-2213, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8869, 5120) (-2213, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell005 :
    qlt (-2213, 1280) (-1767, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2213, 1280) (-1767, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell006 :
    qlt (-1767, 1024) (-4409, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1767, 1024) (-4409, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell007 :
    qlt (-4409, 2560) (-8801, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4409, 2560) (-8801, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell008 :
    qlt (-8801, 5120) (-549, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8801, 5120) (-549, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell009 :
    qlt (-549, 320) (-8767, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-549, 320) (-8767, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell010 :
    qlt (-8767, 5120) (-875, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8767, 5120) (-875, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_063_cell011 :
    qlt (-875, 512) (-8733, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-875, 512) (-8733, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_063 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_063_b = true := by
  simp only [q4F_zneg_063_b, cellsOK, root088_m3_q4F_zneg_063_cell000.1, root088_m3_q4F_zneg_063_cell000.2, root088_m3_q4F_zneg_063_cell001.1, root088_m3_q4F_zneg_063_cell001.2, root088_m3_q4F_zneg_063_cell002.1, root088_m3_q4F_zneg_063_cell002.2, root088_m3_q4F_zneg_063_cell003.1, root088_m3_q4F_zneg_063_cell003.2, root088_m3_q4F_zneg_063_cell004.1, root088_m3_q4F_zneg_063_cell004.2, root088_m3_q4F_zneg_063_cell005.1, root088_m3_q4F_zneg_063_cell005.2, root088_m3_q4F_zneg_063_cell006.1, root088_m3_q4F_zneg_063_cell006.2, root088_m3_q4F_zneg_063_cell007.1, root088_m3_q4F_zneg_063_cell007.2, root088_m3_q4F_zneg_063_cell008.1, root088_m3_q4F_zneg_063_cell008.2, root088_m3_q4F_zneg_063_cell009.1, root088_m3_q4F_zneg_063_cell009.2, root088_m3_q4F_zneg_063_cell010.1, root088_m3_q4F_zneg_063_cell010.2, root088_m3_q4F_zneg_063_cell011.1, root088_m3_q4F_zneg_063_cell011.2, Bool.true_and]

/-- Breakpoints of cells 768..779 of piece `zneg` (q = 4). -/
def q4F_zneg_064_b : List QF := [
  (-8733, 5120), (-2179, 1280), (-8699, 5120), (-4341, 2560),
  (-1733, 1024), (-1081, 640), (-8631, 5120), (-4307, 2560),
  (-8597, 5120), (-429, 256), (-8563, 5120), (-4273, 2560),
  (-8529, 5120)]

private theorem root088_m3_q4F_zneg_064_cell000 :
    qlt (-8733, 5120) (-2179, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8733, 5120) (-2179, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell001 :
    qlt (-2179, 1280) (-8699, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2179, 1280) (-8699, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell002 :
    qlt (-8699, 5120) (-4341, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8699, 5120) (-4341, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell003 :
    qlt (-4341, 2560) (-1733, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4341, 2560) (-1733, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell004 :
    qlt (-1733, 1024) (-1081, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1733, 1024) (-1081, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell005 :
    qlt (-1081, 640) (-8631, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1081, 640) (-8631, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell006 :
    qlt (-8631, 5120) (-4307, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8631, 5120) (-4307, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell007 :
    qlt (-4307, 2560) (-8597, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4307, 2560) (-8597, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell008 :
    qlt (-8597, 5120) (-429, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8597, 5120) (-429, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell009 :
    qlt (-429, 256) (-8563, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-429, 256) (-8563, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell010 :
    qlt (-8563, 5120) (-4273, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8563, 5120) (-4273, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_064_cell011 :
    qlt (-4273, 2560) (-8529, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4273, 2560) (-8529, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_064 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_064_b = true := by
  simp only [q4F_zneg_064_b, cellsOK, root088_m3_q4F_zneg_064_cell000.1, root088_m3_q4F_zneg_064_cell000.2, root088_m3_q4F_zneg_064_cell001.1, root088_m3_q4F_zneg_064_cell001.2, root088_m3_q4F_zneg_064_cell002.1, root088_m3_q4F_zneg_064_cell002.2, root088_m3_q4F_zneg_064_cell003.1, root088_m3_q4F_zneg_064_cell003.2, root088_m3_q4F_zneg_064_cell004.1, root088_m3_q4F_zneg_064_cell004.2, root088_m3_q4F_zneg_064_cell005.1, root088_m3_q4F_zneg_064_cell005.2, root088_m3_q4F_zneg_064_cell006.1, root088_m3_q4F_zneg_064_cell006.2, root088_m3_q4F_zneg_064_cell007.1, root088_m3_q4F_zneg_064_cell007.2, root088_m3_q4F_zneg_064_cell008.1, root088_m3_q4F_zneg_064_cell008.2, root088_m3_q4F_zneg_064_cell009.1, root088_m3_q4F_zneg_064_cell009.2, root088_m3_q4F_zneg_064_cell010.1, root088_m3_q4F_zneg_064_cell010.2, root088_m3_q4F_zneg_064_cell011.1, root088_m3_q4F_zneg_064_cell011.2, Bool.true_and]

/-- Breakpoints of cells 780..791 of piece `zneg` (q = 4). -/
def q4F_zneg_065_b : List QF := [
  (-8529, 5120), (-133, 80), (-1699, 1024), (-4239, 2560),
  (-8461, 5120), (-2111, 1280), (-8427, 5120), (-841, 512),
  (-8393, 5120), (-1047, 640), (-8359, 5120), (-4171, 2560),
  (-1665, 1024)]

private theorem root088_m3_q4F_zneg_065_cell000 :
    qlt (-8529, 5120) (-133, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8529, 5120) (-133, 80)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell001 :
    qlt (-133, 80) (-1699, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-133, 80) (-1699, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell002 :
    qlt (-1699, 1024) (-4239, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1699, 1024) (-4239, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell003 :
    qlt (-4239, 2560) (-8461, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4239, 2560) (-8461, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell004 :
    qlt (-8461, 5120) (-2111, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8461, 5120) (-2111, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell005 :
    qlt (-2111, 1280) (-8427, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2111, 1280) (-8427, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell006 :
    qlt (-8427, 5120) (-841, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8427, 5120) (-841, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell007 :
    qlt (-841, 512) (-8393, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-841, 512) (-8393, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell008 :
    qlt (-8393, 5120) (-1047, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8393, 5120) (-1047, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell009 :
    qlt (-1047, 640) (-8359, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1047, 640) (-8359, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell010 :
    qlt (-8359, 5120) (-4171, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8359, 5120) (-4171, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_065_cell011 :
    qlt (-4171, 2560) (-1665, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4171, 2560) (-1665, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_065 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_065_b = true := by
  simp only [q4F_zneg_065_b, cellsOK, root088_m3_q4F_zneg_065_cell000.1, root088_m3_q4F_zneg_065_cell000.2, root088_m3_q4F_zneg_065_cell001.1, root088_m3_q4F_zneg_065_cell001.2, root088_m3_q4F_zneg_065_cell002.1, root088_m3_q4F_zneg_065_cell002.2, root088_m3_q4F_zneg_065_cell003.1, root088_m3_q4F_zneg_065_cell003.2, root088_m3_q4F_zneg_065_cell004.1, root088_m3_q4F_zneg_065_cell004.2, root088_m3_q4F_zneg_065_cell005.1, root088_m3_q4F_zneg_065_cell005.2, root088_m3_q4F_zneg_065_cell006.1, root088_m3_q4F_zneg_065_cell006.2, root088_m3_q4F_zneg_065_cell007.1, root088_m3_q4F_zneg_065_cell007.2, root088_m3_q4F_zneg_065_cell008.1, root088_m3_q4F_zneg_065_cell008.2, root088_m3_q4F_zneg_065_cell009.1, root088_m3_q4F_zneg_065_cell009.2, root088_m3_q4F_zneg_065_cell010.1, root088_m3_q4F_zneg_065_cell010.2, root088_m3_q4F_zneg_065_cell011.1, root088_m3_q4F_zneg_065_cell011.2, Bool.true_and]

/-- Breakpoints of cells 792..803 of piece `zneg` (q = 4). -/
def q4F_zneg_066_b : List QF := [
  (-1665, 1024), (-2077, 1280), (-8291, 5120), (-4137, 2560),
  (-8257, 5120), (-103, 64), (-8223, 5120), (-4103, 2560),
  (-8189, 5120), (-2043, 1280), (-1631, 1024), (-4069, 2560),
  (-8121, 5120)]

private theorem root088_m3_q4F_zneg_066_cell000 :
    qlt (-1665, 1024) (-2077, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1665, 1024) (-2077, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell001 :
    qlt (-2077, 1280) (-8291, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2077, 1280) (-8291, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell002 :
    qlt (-8291, 5120) (-4137, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8291, 5120) (-4137, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell003 :
    qlt (-4137, 2560) (-8257, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4137, 2560) (-8257, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell004 :
    qlt (-8257, 5120) (-103, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8257, 5120) (-103, 64)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell005 :
    qlt (-103, 64) (-8223, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-103, 64) (-8223, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell006 :
    qlt (-8223, 5120) (-4103, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8223, 5120) (-4103, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell007 :
    qlt (-4103, 2560) (-8189, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4103, 2560) (-8189, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell008 :
    qlt (-8189, 5120) (-2043, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8189, 5120) (-2043, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell009 :
    qlt (-2043, 1280) (-1631, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2043, 1280) (-1631, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell010 :
    qlt (-1631, 1024) (-4069, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1631, 1024) (-4069, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_066_cell011 :
    qlt (-4069, 2560) (-8121, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4069, 2560) (-8121, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_066 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_066_b = true := by
  simp only [q4F_zneg_066_b, cellsOK, root088_m3_q4F_zneg_066_cell000.1, root088_m3_q4F_zneg_066_cell000.2, root088_m3_q4F_zneg_066_cell001.1, root088_m3_q4F_zneg_066_cell001.2, root088_m3_q4F_zneg_066_cell002.1, root088_m3_q4F_zneg_066_cell002.2, root088_m3_q4F_zneg_066_cell003.1, root088_m3_q4F_zneg_066_cell003.2, root088_m3_q4F_zneg_066_cell004.1, root088_m3_q4F_zneg_066_cell004.2, root088_m3_q4F_zneg_066_cell005.1, root088_m3_q4F_zneg_066_cell005.2, root088_m3_q4F_zneg_066_cell006.1, root088_m3_q4F_zneg_066_cell006.2, root088_m3_q4F_zneg_066_cell007.1, root088_m3_q4F_zneg_066_cell007.2, root088_m3_q4F_zneg_066_cell008.1, root088_m3_q4F_zneg_066_cell008.2, root088_m3_q4F_zneg_066_cell009.1, root088_m3_q4F_zneg_066_cell009.2, root088_m3_q4F_zneg_066_cell010.1, root088_m3_q4F_zneg_066_cell010.2, root088_m3_q4F_zneg_066_cell011.1, root088_m3_q4F_zneg_066_cell011.2, Bool.true_and]

/-- Breakpoints of cells 804..815 of piece `zneg` (q = 4). -/
def q4F_zneg_067_b : List QF := [
  (-8121, 5120), (-1013, 640), (-8087, 5120), (-807, 512),
  (-8053, 5120), (-2009, 1280), (-8019, 5120), (-4001, 2560),
  (-1597, 1024), (-249, 160), (-7951, 5120), (-3967, 2560),
  (-7917, 5120)]

private theorem root088_m3_q4F_zneg_067_cell000 :
    qlt (-8121, 5120) (-1013, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8121, 5120) (-1013, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell001 :
    qlt (-1013, 640) (-8087, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1013, 640) (-8087, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell002 :
    qlt (-8087, 5120) (-807, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8087, 5120) (-807, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell003 :
    qlt (-807, 512) (-8053, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-807, 512) (-8053, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell004 :
    qlt (-8053, 5120) (-2009, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8053, 5120) (-2009, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell005 :
    qlt (-2009, 1280) (-8019, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2009, 1280) (-8019, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell006 :
    qlt (-8019, 5120) (-4001, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8019, 5120) (-4001, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell007 :
    qlt (-4001, 2560) (-1597, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4001, 2560) (-1597, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell008 :
    qlt (-1597, 1024) (-249, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1597, 1024) (-249, 160)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell009 :
    qlt (-249, 160) (-7951, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-249, 160) (-7951, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell010 :
    qlt (-7951, 5120) (-3967, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7951, 5120) (-3967, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_067_cell011 :
    qlt (-3967, 2560) (-7917, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3967, 2560) (-7917, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_067 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_067_b = true := by
  simp only [q4F_zneg_067_b, cellsOK, root088_m3_q4F_zneg_067_cell000.1, root088_m3_q4F_zneg_067_cell000.2, root088_m3_q4F_zneg_067_cell001.1, root088_m3_q4F_zneg_067_cell001.2, root088_m3_q4F_zneg_067_cell002.1, root088_m3_q4F_zneg_067_cell002.2, root088_m3_q4F_zneg_067_cell003.1, root088_m3_q4F_zneg_067_cell003.2, root088_m3_q4F_zneg_067_cell004.1, root088_m3_q4F_zneg_067_cell004.2, root088_m3_q4F_zneg_067_cell005.1, root088_m3_q4F_zneg_067_cell005.2, root088_m3_q4F_zneg_067_cell006.1, root088_m3_q4F_zneg_067_cell006.2, root088_m3_q4F_zneg_067_cell007.1, root088_m3_q4F_zneg_067_cell007.2, root088_m3_q4F_zneg_067_cell008.1, root088_m3_q4F_zneg_067_cell008.2, root088_m3_q4F_zneg_067_cell009.1, root088_m3_q4F_zneg_067_cell009.2, root088_m3_q4F_zneg_067_cell010.1, root088_m3_q4F_zneg_067_cell010.2, root088_m3_q4F_zneg_067_cell011.1, root088_m3_q4F_zneg_067_cell011.2, Bool.true_and]

/-- Breakpoints of cells 816..827 of piece `zneg` (q = 4). -/
def q4F_zneg_068_b : List QF := [
  (-7917, 5120), (-395, 256), (-7883, 5120), (-3933, 2560),
  (-7849, 5120), (-979, 640), (-1563, 1024), (-3899, 2560),
  (-7781, 5120), (-1941, 1280), (-7747, 5120), (-773, 512),
  (-7713, 5120)]

private theorem root088_m3_q4F_zneg_068_cell000 :
    qlt (-7917, 5120) (-395, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7917, 5120) (-395, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell001 :
    qlt (-395, 256) (-7883, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-395, 256) (-7883, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell002 :
    qlt (-7883, 5120) (-3933, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7883, 5120) (-3933, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell003 :
    qlt (-3933, 2560) (-7849, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3933, 2560) (-7849, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell004 :
    qlt (-7849, 5120) (-979, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7849, 5120) (-979, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell005 :
    qlt (-979, 640) (-1563, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-979, 640) (-1563, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell006 :
    qlt (-1563, 1024) (-3899, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1563, 1024) (-3899, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell007 :
    qlt (-3899, 2560) (-7781, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3899, 2560) (-7781, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell008 :
    qlt (-7781, 5120) (-1941, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7781, 5120) (-1941, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell009 :
    qlt (-1941, 1280) (-7747, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1941, 1280) (-7747, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell010 :
    qlt (-7747, 5120) (-773, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7747, 5120) (-773, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_068_cell011 :
    qlt (-773, 512) (-7713, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-773, 512) (-7713, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_068 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_068_b = true := by
  simp only [q4F_zneg_068_b, cellsOK, root088_m3_q4F_zneg_068_cell000.1, root088_m3_q4F_zneg_068_cell000.2, root088_m3_q4F_zneg_068_cell001.1, root088_m3_q4F_zneg_068_cell001.2, root088_m3_q4F_zneg_068_cell002.1, root088_m3_q4F_zneg_068_cell002.2, root088_m3_q4F_zneg_068_cell003.1, root088_m3_q4F_zneg_068_cell003.2, root088_m3_q4F_zneg_068_cell004.1, root088_m3_q4F_zneg_068_cell004.2, root088_m3_q4F_zneg_068_cell005.1, root088_m3_q4F_zneg_068_cell005.2, root088_m3_q4F_zneg_068_cell006.1, root088_m3_q4F_zneg_068_cell006.2, root088_m3_q4F_zneg_068_cell007.1, root088_m3_q4F_zneg_068_cell007.2, root088_m3_q4F_zneg_068_cell008.1, root088_m3_q4F_zneg_068_cell008.2, root088_m3_q4F_zneg_068_cell009.1, root088_m3_q4F_zneg_068_cell009.2, root088_m3_q4F_zneg_068_cell010.1, root088_m3_q4F_zneg_068_cell010.2, root088_m3_q4F_zneg_068_cell011.1, root088_m3_q4F_zneg_068_cell011.2, Bool.true_and]

/-- Breakpoints of cells 828..839 of piece `zneg` (q = 4). -/
def q4F_zneg_069_b : List QF := [
  (-7713, 5120), (-481, 320), (-7679, 5120), (-3831, 2560),
  (-1529, 1024), (-1907, 1280), (-7611, 5120), (-3797, 2560),
  (-7577, 5120), (-189, 128), (-7543, 5120), (-3763, 2560),
  (-7509, 5120)]

private theorem root088_m3_q4F_zneg_069_cell000 :
    qlt (-7713, 5120) (-481, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7713, 5120) (-481, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell001 :
    qlt (-481, 320) (-7679, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-481, 320) (-7679, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell002 :
    qlt (-7679, 5120) (-3831, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7679, 5120) (-3831, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell003 :
    qlt (-3831, 2560) (-1529, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3831, 2560) (-1529, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell004 :
    qlt (-1529, 1024) (-1907, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1529, 1024) (-1907, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell005 :
    qlt (-1907, 1280) (-7611, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1907, 1280) (-7611, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell006 :
    qlt (-7611, 5120) (-3797, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7611, 5120) (-3797, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell007 :
    qlt (-3797, 2560) (-7577, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3797, 2560) (-7577, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell008 :
    qlt (-7577, 5120) (-189, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7577, 5120) (-189, 128)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell009 :
    qlt (-189, 128) (-7543, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-189, 128) (-7543, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell010 :
    qlt (-7543, 5120) (-3763, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-7543, 5120) (-3763, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_069_cell011 :
    qlt (-3763, 2560) (-7509, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3763, 2560) (-7509, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_069 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_069_b = true := by
  simp only [q4F_zneg_069_b, cellsOK, root088_m3_q4F_zneg_069_cell000.1, root088_m3_q4F_zneg_069_cell000.2, root088_m3_q4F_zneg_069_cell001.1, root088_m3_q4F_zneg_069_cell001.2, root088_m3_q4F_zneg_069_cell002.1, root088_m3_q4F_zneg_069_cell002.2, root088_m3_q4F_zneg_069_cell003.1, root088_m3_q4F_zneg_069_cell003.2, root088_m3_q4F_zneg_069_cell004.1, root088_m3_q4F_zneg_069_cell004.2, root088_m3_q4F_zneg_069_cell005.1, root088_m3_q4F_zneg_069_cell005.2, root088_m3_q4F_zneg_069_cell006.1, root088_m3_q4F_zneg_069_cell006.2, root088_m3_q4F_zneg_069_cell007.1, root088_m3_q4F_zneg_069_cell007.2, root088_m3_q4F_zneg_069_cell008.1, root088_m3_q4F_zneg_069_cell008.2, root088_m3_q4F_zneg_069_cell009.1, root088_m3_q4F_zneg_069_cell009.2, root088_m3_q4F_zneg_069_cell010.1, root088_m3_q4F_zneg_069_cell010.2, root088_m3_q4F_zneg_069_cell011.1, root088_m3_q4F_zneg_069_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
