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

/-- Breakpoints of cells 168..179 of piece `zneg` (q = 2). -/
def q2F_zneg_014_b : List QF := [
  (-1161, 640), (-9281, 5120), (-4637, 2560), (-9267, 5120),
  (-463, 256), (-9253, 5120), (-4623, 2560), (-9239, 5120),
  (-577, 320), (-1845, 1024), (-4609, 2560), (-9211, 5120),
  (-2301, 1280)]

private theorem root088_m3_q2F_zneg_014_cell000 :
    qlt (-1161, 640) (-9281, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1161, 640) (-9281, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell001 :
    qlt (-9281, 5120) (-4637, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9281, 5120) (-4637, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell002 :
    qlt (-4637, 2560) (-9267, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4637, 2560) (-9267, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell003 :
    qlt (-9267, 5120) (-463, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9267, 5120) (-463, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell004 :
    qlt (-463, 256) (-9253, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-463, 256) (-9253, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell005 :
    qlt (-9253, 5120) (-4623, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9253, 5120) (-4623, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell006 :
    qlt (-4623, 2560) (-9239, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4623, 2560) (-9239, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell007 :
    qlt (-9239, 5120) (-577, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9239, 5120) (-577, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell008 :
    qlt (-577, 320) (-1845, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-577, 320) (-1845, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell009 :
    qlt (-1845, 1024) (-4609, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1845, 1024) (-4609, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell010 :
    qlt (-4609, 2560) (-9211, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4609, 2560) (-9211, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_014_cell011 :
    qlt (-9211, 5120) (-2301, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9211, 5120) (-2301, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_014 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_014_b = true := by
  simp only [q2F_zneg_014_b, cellsOK, root088_m3_q2F_zneg_014_cell000.1, root088_m3_q2F_zneg_014_cell000.2, root088_m3_q2F_zneg_014_cell001.1, root088_m3_q2F_zneg_014_cell001.2, root088_m3_q2F_zneg_014_cell002.1, root088_m3_q2F_zneg_014_cell002.2, root088_m3_q2F_zneg_014_cell003.1, root088_m3_q2F_zneg_014_cell003.2, root088_m3_q2F_zneg_014_cell004.1, root088_m3_q2F_zneg_014_cell004.2, root088_m3_q2F_zneg_014_cell005.1, root088_m3_q2F_zneg_014_cell005.2, root088_m3_q2F_zneg_014_cell006.1, root088_m3_q2F_zneg_014_cell006.2, root088_m3_q2F_zneg_014_cell007.1, root088_m3_q2F_zneg_014_cell007.2, root088_m3_q2F_zneg_014_cell008.1, root088_m3_q2F_zneg_014_cell008.2, root088_m3_q2F_zneg_014_cell009.1, root088_m3_q2F_zneg_014_cell009.2, root088_m3_q2F_zneg_014_cell010.1, root088_m3_q2F_zneg_014_cell010.2, root088_m3_q2F_zneg_014_cell011.1, root088_m3_q2F_zneg_014_cell011.2, Bool.true_and]

/-- Breakpoints of cells 180..191 of piece `zneg` (q = 2). -/
def q2F_zneg_015_b : List QF := [
  (-2301, 1280), (-9197, 5120), (-919, 512), (-9183, 5120),
  (-1147, 640), (-9169, 5120), (-4581, 2560), (-1831, 1024),
  (-2287, 1280), (-9141, 5120), (-4567, 2560), (-9127, 5120),
  (-57, 32)]

private theorem root088_m3_q2F_zneg_015_cell000 :
    qlt (-2301, 1280) (-9197, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2301, 1280) (-9197, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell001 :
    qlt (-9197, 5120) (-919, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9197, 5120) (-919, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell002 :
    qlt (-919, 512) (-9183, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-919, 512) (-9183, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell003 :
    qlt (-9183, 5120) (-1147, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9183, 5120) (-1147, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell004 :
    qlt (-1147, 640) (-9169, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1147, 640) (-9169, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell005 :
    qlt (-9169, 5120) (-4581, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9169, 5120) (-4581, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell006 :
    qlt (-4581, 2560) (-1831, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4581, 2560) (-1831, 1024)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell007 :
    qlt (-1831, 1024) (-2287, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1831, 1024) (-2287, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell008 :
    qlt (-2287, 1280) (-9141, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2287, 1280) (-9141, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell009 :
    qlt (-9141, 5120) (-4567, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9141, 5120) (-4567, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell010 :
    qlt (-4567, 2560) (-9127, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4567, 2560) (-9127, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_015_cell011 :
    qlt (-9127, 5120) (-57, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9127, 5120) (-57, 32)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_015 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_015_b = true := by
  simp only [q2F_zneg_015_b, cellsOK, root088_m3_q2F_zneg_015_cell000.1, root088_m3_q2F_zneg_015_cell000.2, root088_m3_q2F_zneg_015_cell001.1, root088_m3_q2F_zneg_015_cell001.2, root088_m3_q2F_zneg_015_cell002.1, root088_m3_q2F_zneg_015_cell002.2, root088_m3_q2F_zneg_015_cell003.1, root088_m3_q2F_zneg_015_cell003.2, root088_m3_q2F_zneg_015_cell004.1, root088_m3_q2F_zneg_015_cell004.2, root088_m3_q2F_zneg_015_cell005.1, root088_m3_q2F_zneg_015_cell005.2, root088_m3_q2F_zneg_015_cell006.1, root088_m3_q2F_zneg_015_cell006.2, root088_m3_q2F_zneg_015_cell007.1, root088_m3_q2F_zneg_015_cell007.2, root088_m3_q2F_zneg_015_cell008.1, root088_m3_q2F_zneg_015_cell008.2, root088_m3_q2F_zneg_015_cell009.1, root088_m3_q2F_zneg_015_cell009.2, root088_m3_q2F_zneg_015_cell010.1, root088_m3_q2F_zneg_015_cell010.2, root088_m3_q2F_zneg_015_cell011.1, root088_m3_q2F_zneg_015_cell011.2, Bool.true_and]

/-- Breakpoints of cells 192..203 of piece `zneg` (q = 2). -/
def q2F_zneg_016_b : List QF := [
  (-57, 32), (-9113, 5120), (-4553, 2560), (-9099, 5120),
  (-2273, 1280), (-4539, 2560), (-1133, 640), (-905, 512),
  (-2259, 1280), (-4511, 2560), (-563, 320), (-4497, 2560),
  (-449, 256)]

private theorem root088_m3_q2F_zneg_016_cell000 :
    qlt (-57, 32) (-9113, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-57, 32) (-9113, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell001 :
    qlt (-9113, 5120) (-4553, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9113, 5120) (-4553, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell002 :
    qlt (-4553, 2560) (-9099, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4553, 2560) (-9099, 5120)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell003 :
    qlt (-9099, 5120) (-2273, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-9099, 5120) (-2273, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell004 :
    qlt (-2273, 1280) (-4539, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2273, 1280) (-4539, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell005 :
    qlt (-4539, 2560) (-1133, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4539, 2560) (-1133, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell006 :
    qlt (-1133, 640) (-905, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1133, 640) (-905, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell007 :
    qlt (-905, 512) (-2259, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-905, 512) (-2259, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell008 :
    qlt (-2259, 1280) (-4511, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2259, 1280) (-4511, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell009 :
    qlt (-4511, 2560) (-563, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4511, 2560) (-563, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell010 :
    qlt (-563, 320) (-4497, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-563, 320) (-4497, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_016_cell011 :
    qlt (-4497, 2560) (-449, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4497, 2560) (-449, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_016 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_016_b = true := by
  simp only [q2F_zneg_016_b, cellsOK, root088_m3_q2F_zneg_016_cell000.1, root088_m3_q2F_zneg_016_cell000.2, root088_m3_q2F_zneg_016_cell001.1, root088_m3_q2F_zneg_016_cell001.2, root088_m3_q2F_zneg_016_cell002.1, root088_m3_q2F_zneg_016_cell002.2, root088_m3_q2F_zneg_016_cell003.1, root088_m3_q2F_zneg_016_cell003.2, root088_m3_q2F_zneg_016_cell004.1, root088_m3_q2F_zneg_016_cell004.2, root088_m3_q2F_zneg_016_cell005.1, root088_m3_q2F_zneg_016_cell005.2, root088_m3_q2F_zneg_016_cell006.1, root088_m3_q2F_zneg_016_cell006.2, root088_m3_q2F_zneg_016_cell007.1, root088_m3_q2F_zneg_016_cell007.2, root088_m3_q2F_zneg_016_cell008.1, root088_m3_q2F_zneg_016_cell008.2, root088_m3_q2F_zneg_016_cell009.1, root088_m3_q2F_zneg_016_cell009.2, root088_m3_q2F_zneg_016_cell010.1, root088_m3_q2F_zneg_016_cell010.2, root088_m3_q2F_zneg_016_cell011.1, root088_m3_q2F_zneg_016_cell011.2, Bool.true_and]

/-- Breakpoints of cells 204..215 of piece `zneg` (q = 2). -/
def q2F_zneg_017_b : List QF := [
  (-449, 256), (-4483, 2560), (-1119, 640), (-4469, 2560),
  (-2231, 1280), (-891, 512), (-139, 80), (-4441, 2560),
  (-2217, 1280), (-4427, 2560), (-221, 128), (-4413, 2560),
  (-2203, 1280)]

private theorem root088_m3_q2F_zneg_017_cell000 :
    qlt (-449, 256) (-4483, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-449, 256) (-4483, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell001 :
    qlt (-4483, 2560) (-1119, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4483, 2560) (-1119, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell002 :
    qlt (-1119, 640) (-4469, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1119, 640) (-4469, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell003 :
    qlt (-4469, 2560) (-2231, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4469, 2560) (-2231, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell004 :
    qlt (-2231, 1280) (-891, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2231, 1280) (-891, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell005 :
    qlt (-891, 512) (-139, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-891, 512) (-139, 80)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell006 :
    qlt (-139, 80) (-4441, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-139, 80) (-4441, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell007 :
    qlt (-4441, 2560) (-2217, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4441, 2560) (-2217, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell008 :
    qlt (-2217, 1280) (-4427, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2217, 1280) (-4427, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell009 :
    qlt (-4427, 2560) (-221, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4427, 2560) (-221, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell010 :
    qlt (-221, 128) (-4413, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-221, 128) (-4413, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_017_cell011 :
    qlt (-4413, 2560) (-2203, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4413, 2560) (-2203, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_017 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_017_b = true := by
  simp only [q2F_zneg_017_b, cellsOK, root088_m3_q2F_zneg_017_cell000.1, root088_m3_q2F_zneg_017_cell000.2, root088_m3_q2F_zneg_017_cell001.1, root088_m3_q2F_zneg_017_cell001.2, root088_m3_q2F_zneg_017_cell002.1, root088_m3_q2F_zneg_017_cell002.2, root088_m3_q2F_zneg_017_cell003.1, root088_m3_q2F_zneg_017_cell003.2, root088_m3_q2F_zneg_017_cell004.1, root088_m3_q2F_zneg_017_cell004.2, root088_m3_q2F_zneg_017_cell005.1, root088_m3_q2F_zneg_017_cell005.2, root088_m3_q2F_zneg_017_cell006.1, root088_m3_q2F_zneg_017_cell006.2, root088_m3_q2F_zneg_017_cell007.1, root088_m3_q2F_zneg_017_cell007.2, root088_m3_q2F_zneg_017_cell008.1, root088_m3_q2F_zneg_017_cell008.2, root088_m3_q2F_zneg_017_cell009.1, root088_m3_q2F_zneg_017_cell009.2, root088_m3_q2F_zneg_017_cell010.1, root088_m3_q2F_zneg_017_cell010.2, root088_m3_q2F_zneg_017_cell011.1, root088_m3_q2F_zneg_017_cell011.2, Bool.true_and]

/-- Breakpoints of cells 216..227 of piece `zneg` (q = 2). -/
def q2F_zneg_018_b : List QF := [
  (-2203, 1280), (-4399, 2560), (-549, 320), (-877, 512),
  (-2189, 1280), (-4371, 2560), (-1091, 640), (-4357, 2560),
  (-435, 256), (-4343, 2560), (-271, 160), (-4329, 2560),
  (-2161, 1280)]

private theorem root088_m3_q2F_zneg_018_cell000 :
    qlt (-2203, 1280) (-4399, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2203, 1280) (-4399, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell001 :
    qlt (-4399, 2560) (-549, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4399, 2560) (-549, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell002 :
    qlt (-549, 320) (-877, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-549, 320) (-877, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell003 :
    qlt (-877, 512) (-2189, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-877, 512) (-2189, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell004 :
    qlt (-2189, 1280) (-4371, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2189, 1280) (-4371, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell005 :
    qlt (-4371, 2560) (-1091, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4371, 2560) (-1091, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell006 :
    qlt (-1091, 640) (-4357, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1091, 640) (-4357, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell007 :
    qlt (-4357, 2560) (-435, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4357, 2560) (-435, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell008 :
    qlt (-435, 256) (-4343, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-435, 256) (-4343, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell009 :
    qlt (-4343, 2560) (-271, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4343, 2560) (-271, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell010 :
    qlt (-271, 160) (-4329, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-271, 160) (-4329, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_018_cell011 :
    qlt (-4329, 2560) (-2161, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4329, 2560) (-2161, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_018 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_018_b = true := by
  simp only [q2F_zneg_018_b, cellsOK, root088_m3_q2F_zneg_018_cell000.1, root088_m3_q2F_zneg_018_cell000.2, root088_m3_q2F_zneg_018_cell001.1, root088_m3_q2F_zneg_018_cell001.2, root088_m3_q2F_zneg_018_cell002.1, root088_m3_q2F_zneg_018_cell002.2, root088_m3_q2F_zneg_018_cell003.1, root088_m3_q2F_zneg_018_cell003.2, root088_m3_q2F_zneg_018_cell004.1, root088_m3_q2F_zneg_018_cell004.2, root088_m3_q2F_zneg_018_cell005.1, root088_m3_q2F_zneg_018_cell005.2, root088_m3_q2F_zneg_018_cell006.1, root088_m3_q2F_zneg_018_cell006.2, root088_m3_q2F_zneg_018_cell007.1, root088_m3_q2F_zneg_018_cell007.2, root088_m3_q2F_zneg_018_cell008.1, root088_m3_q2F_zneg_018_cell008.2, root088_m3_q2F_zneg_018_cell009.1, root088_m3_q2F_zneg_018_cell009.2, root088_m3_q2F_zneg_018_cell010.1, root088_m3_q2F_zneg_018_cell010.2, root088_m3_q2F_zneg_018_cell011.1, root088_m3_q2F_zneg_018_cell011.2, Bool.true_and]

/-- Breakpoints of cells 228..239 of piece `zneg` (q = 2). -/
def q2F_zneg_019_b : List QF := [
  (-2161, 1280), (-863, 512), (-1077, 640), (-4301, 2560),
  (-2147, 1280), (-4287, 2560), (-107, 64), (-4273, 2560),
  (-2133, 1280), (-4259, 2560), (-1063, 640), (-849, 512),
  (-2119, 1280)]

private theorem root088_m3_q2F_zneg_019_cell000 :
    qlt (-2161, 1280) (-863, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2161, 1280) (-863, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell001 :
    qlt (-863, 512) (-1077, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-863, 512) (-1077, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell002 :
    qlt (-1077, 640) (-4301, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1077, 640) (-4301, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell003 :
    qlt (-4301, 2560) (-2147, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4301, 2560) (-2147, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell004 :
    qlt (-2147, 1280) (-4287, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2147, 1280) (-4287, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell005 :
    qlt (-4287, 2560) (-107, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4287, 2560) (-107, 64)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell006 :
    qlt (-107, 64) (-4273, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-107, 64) (-4273, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell007 :
    qlt (-4273, 2560) (-2133, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4273, 2560) (-2133, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell008 :
    qlt (-2133, 1280) (-4259, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2133, 1280) (-4259, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell009 :
    qlt (-4259, 2560) (-1063, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4259, 2560) (-1063, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell010 :
    qlt (-1063, 640) (-849, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1063, 640) (-849, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_019_cell011 :
    qlt (-849, 512) (-2119, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-849, 512) (-2119, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_019 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_019_b = true := by
  simp only [q2F_zneg_019_b, cellsOK, root088_m3_q2F_zneg_019_cell000.1, root088_m3_q2F_zneg_019_cell000.2, root088_m3_q2F_zneg_019_cell001.1, root088_m3_q2F_zneg_019_cell001.2, root088_m3_q2F_zneg_019_cell002.1, root088_m3_q2F_zneg_019_cell002.2, root088_m3_q2F_zneg_019_cell003.1, root088_m3_q2F_zneg_019_cell003.2, root088_m3_q2F_zneg_019_cell004.1, root088_m3_q2F_zneg_019_cell004.2, root088_m3_q2F_zneg_019_cell005.1, root088_m3_q2F_zneg_019_cell005.2, root088_m3_q2F_zneg_019_cell006.1, root088_m3_q2F_zneg_019_cell006.2, root088_m3_q2F_zneg_019_cell007.1, root088_m3_q2F_zneg_019_cell007.2, root088_m3_q2F_zneg_019_cell008.1, root088_m3_q2F_zneg_019_cell008.2, root088_m3_q2F_zneg_019_cell009.1, root088_m3_q2F_zneg_019_cell009.2, root088_m3_q2F_zneg_019_cell010.1, root088_m3_q2F_zneg_019_cell010.2, root088_m3_q2F_zneg_019_cell011.1, root088_m3_q2F_zneg_019_cell011.2, Bool.true_and]

/-- Breakpoints of cells 240..251 of piece `zneg` (q = 2). -/
def q2F_zneg_020_b : List QF := [
  (-2119, 1280), (-4231, 2560), (-33, 20), (-4217, 2560),
  (-421, 256), (-4203, 2560), (-1049, 640), (-4189, 2560),
  (-2091, 1280), (-835, 512), (-521, 320), (-4161, 2560),
  (-2077, 1280)]

private theorem root088_m3_q2F_zneg_020_cell000 :
    qlt (-2119, 1280) (-4231, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2119, 1280) (-4231, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell001 :
    qlt (-4231, 2560) (-33, 20) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4231, 2560) (-33, 20)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell002 :
    qlt (-33, 20) (-4217, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-33, 20) (-4217, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell003 :
    qlt (-4217, 2560) (-421, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4217, 2560) (-421, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell004 :
    qlt (-421, 256) (-4203, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-421, 256) (-4203, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell005 :
    qlt (-4203, 2560) (-1049, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4203, 2560) (-1049, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell006 :
    qlt (-1049, 640) (-4189, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1049, 640) (-4189, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell007 :
    qlt (-4189, 2560) (-2091, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4189, 2560) (-2091, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell008 :
    qlt (-2091, 1280) (-835, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-2091, 1280) (-835, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell009 :
    qlt (-835, 512) (-521, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-835, 512) (-521, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell010 :
    qlt (-521, 320) (-4161, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-521, 320) (-4161, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_020_cell011 :
    qlt (-4161, 2560) (-2077, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-4161, 2560) (-2077, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_020 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_020_b = true := by
  simp only [q2F_zneg_020_b, cellsOK, root088_m3_q2F_zneg_020_cell000.1, root088_m3_q2F_zneg_020_cell000.2, root088_m3_q2F_zneg_020_cell001.1, root088_m3_q2F_zneg_020_cell001.2, root088_m3_q2F_zneg_020_cell002.1, root088_m3_q2F_zneg_020_cell002.2, root088_m3_q2F_zneg_020_cell003.1, root088_m3_q2F_zneg_020_cell003.2, root088_m3_q2F_zneg_020_cell004.1, root088_m3_q2F_zneg_020_cell004.2, root088_m3_q2F_zneg_020_cell005.1, root088_m3_q2F_zneg_020_cell005.2, root088_m3_q2F_zneg_020_cell006.1, root088_m3_q2F_zneg_020_cell006.2, root088_m3_q2F_zneg_020_cell007.1, root088_m3_q2F_zneg_020_cell007.2, root088_m3_q2F_zneg_020_cell008.1, root088_m3_q2F_zneg_020_cell008.2, root088_m3_q2F_zneg_020_cell009.1, root088_m3_q2F_zneg_020_cell009.2, root088_m3_q2F_zneg_020_cell010.1, root088_m3_q2F_zneg_020_cell010.2, root088_m3_q2F_zneg_020_cell011.1, root088_m3_q2F_zneg_020_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
