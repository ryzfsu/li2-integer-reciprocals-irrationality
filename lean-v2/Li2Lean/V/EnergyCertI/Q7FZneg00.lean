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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 0..12 of piece `zneg` (q = 7). -/
def q7F_zneg_000_b : List QF := [
  (-7, 1), (-17919, 2560), (-8959, 1280), (-17917, 2560),
  (-4479, 640), (-3583, 512), (-8957, 1280), (-2239, 320),
  (-1791, 256), (-4477, 640), (-8953, 1280), (-1119, 160),
  (-8951, 1280), (-895, 128)]

private theorem q7F_zneg_000_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-7, 1) (-17919, 2560)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17919, 2560) (-8959, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8959, 1280) (-17917, 2560)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17917, 2560) (-4479, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4479, 640) (-3583, 512)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-3583, 512) (-8957, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8957, 1280) (-2239, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2239, 320) (-1791, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1791, 256) (-4477, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4477, 640) (-8953, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8953, 1280) (-1119, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1119, 160) (-8951, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_000_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8951, 1280) (-895, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_000 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_000_b = true := by
  simp only [q7F_zneg_000_b, cellsOK, q7F_zneg_000_cell0, q7F_zneg_000_cell1, q7F_zneg_000_cell2, q7F_zneg_000_cell3, q7F_zneg_000_cell4, q7F_zneg_000_cell5, q7F_zneg_000_cell6, q7F_zneg_000_cell7, q7F_zneg_000_cell8, q7F_zneg_000_cell9, q7F_zneg_000_cell10, q7F_zneg_000_cell11, q7F_zneg_000_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 13..25 of piece `zneg` (q = 7). -/
def q7F_zneg_001_b : List QF := [
  (-895, 128), (-8949, 1280), (-2237, 320), (-8947, 1280),
  (-4473, 640), (-1789, 256), (-559, 80), (-8943, 1280),
  (-4471, 640), (-8941, 1280), (-447, 64), (-4469, 640),
  (-1117, 160), (-4467, 640)]

private theorem q7F_zneg_001_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-895, 128) (-8949, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8949, 1280) (-2237, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2237, 320) (-8947, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8947, 1280) (-4473, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4473, 640) (-1789, 256)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1789, 256) (-559, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-559, 80) (-8943, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8943, 1280) (-4471, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4471, 640) (-8941, 1280)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8941, 1280) (-447, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-447, 64) (-4469, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4469, 640) (-1117, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_001_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1117, 160) (-4467, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_001 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_001_b = true := by
  simp only [q7F_zneg_001_b, cellsOK, q7F_zneg_001_cell0, q7F_zneg_001_cell1, q7F_zneg_001_cell2, q7F_zneg_001_cell3, q7F_zneg_001_cell4, q7F_zneg_001_cell5, q7F_zneg_001_cell6, q7F_zneg_001_cell7, q7F_zneg_001_cell8, q7F_zneg_001_cell9, q7F_zneg_001_cell10, q7F_zneg_001_cell11, q7F_zneg_001_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 26..38 of piece `zneg` (q = 7). -/
def q7F_zneg_002_b : List QF := [
  (-4467, 640), (-2233, 320), (-893, 128), (-279, 40),
  (-4463, 640), (-2231, 320), (-4461, 640), (-223, 32),
  (-4459, 640), (-2229, 320), (-4457, 640), (-557, 80),
  (-891, 128), (-2227, 320)]

private theorem q7F_zneg_002_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4467, 640) (-2233, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2233, 320) (-893, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-893, 128) (-279, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-279, 40) (-4463, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4463, 640) (-2231, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2231, 320) (-4461, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4461, 640) (-223, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-223, 32) (-4459, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4459, 640) (-2229, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2229, 320) (-4457, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4457, 640) (-557, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-557, 80) (-891, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_002_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-891, 128) (-2227, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_002 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_002_b = true := by
  simp only [q7F_zneg_002_b, cellsOK, q7F_zneg_002_cell0, q7F_zneg_002_cell1, q7F_zneg_002_cell2, q7F_zneg_002_cell3, q7F_zneg_002_cell4, q7F_zneg_002_cell5, q7F_zneg_002_cell6, q7F_zneg_002_cell7, q7F_zneg_002_cell8, q7F_zneg_002_cell9, q7F_zneg_002_cell10, q7F_zneg_002_cell11, q7F_zneg_002_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 39..51 of piece `zneg` (q = 7). -/
def q7F_zneg_003_b : List QF := [
  (-2227, 320), (-4453, 640), (-1113, 160), (-4451, 640),
  (-445, 64), (-4449, 640), (-139, 20), (-4447, 640),
  (-2223, 320), (-889, 128), (-1111, 160), (-4443, 640),
  (-2221, 320), (-4441, 640)]

private theorem q7F_zneg_003_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2227, 320) (-4453, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4453, 640) (-1113, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1113, 160) (-4451, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4451, 640) (-445, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-445, 64) (-4449, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4449, 640) (-139, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-139, 20) (-4447, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4447, 640) (-2223, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2223, 320) (-889, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-889, 128) (-1111, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1111, 160) (-4443, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4443, 640) (-2221, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_003_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2221, 320) (-4441, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_003 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_003_b = true := by
  simp only [q7F_zneg_003_b, cellsOK, q7F_zneg_003_cell0, q7F_zneg_003_cell1, q7F_zneg_003_cell2, q7F_zneg_003_cell3, q7F_zneg_003_cell4, q7F_zneg_003_cell5, q7F_zneg_003_cell6, q7F_zneg_003_cell7, q7F_zneg_003_cell8, q7F_zneg_003_cell9, q7F_zneg_003_cell10, q7F_zneg_003_cell11, q7F_zneg_003_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 52..64 of piece `zneg` (q = 7). -/
def q7F_zneg_004_b : List QF := [
  (-4441, 640), (-111, 16), (-4439, 640), (-2219, 320),
  (-4437, 640), (-1109, 160), (-887, 128), (-2217, 320),
  (-4433, 640), (-277, 40), (-4431, 640), (-443, 64),
  (-4429, 640), (-1107, 160)]

private theorem q7F_zneg_004_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4441, 640) (-111, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-111, 16) (-4439, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4439, 640) (-2219, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2219, 320) (-4437, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4437, 640) (-1109, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1109, 160) (-887, 128)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-887, 128) (-2217, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2217, 320) (-4433, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4433, 640) (-277, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-277, 40) (-4431, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4431, 640) (-443, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-443, 64) (-4429, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_004_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4429, 640) (-1107, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_004 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_004_b = true := by
  simp only [q7F_zneg_004_b, cellsOK, q7F_zneg_004_cell0, q7F_zneg_004_cell1, q7F_zneg_004_cell2, q7F_zneg_004_cell3, q7F_zneg_004_cell4, q7F_zneg_004_cell5, q7F_zneg_004_cell6, q7F_zneg_004_cell7, q7F_zneg_004_cell8, q7F_zneg_004_cell9, q7F_zneg_004_cell10, q7F_zneg_004_cell11, q7F_zneg_004_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 65..77 of piece `zneg` (q = 7). -/
def q7F_zneg_005_b : List QF := [
  (-1107, 160), (-4427, 640), (-2213, 320), (-553, 80),
  (-2211, 320), (-221, 32), (-2209, 320), (-69, 10),
  (-2207, 320), (-1103, 160), (-441, 64), (-551, 80),
  (-2203, 320), (-1101, 160)]

private theorem q7F_zneg_005_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1107, 160) (-4427, 640)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-4427, 640) (-2213, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2213, 320) (-553, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-553, 80) (-2211, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2211, 320) (-221, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-221, 32) (-2209, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2209, 320) (-69, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-69, 10) (-2207, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2207, 320) (-1103, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1103, 160) (-441, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-441, 64) (-551, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-551, 80) (-2203, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_005_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2203, 320) (-1101, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_005 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_005_b = true := by
  simp only [q7F_zneg_005_b, cellsOK, q7F_zneg_005_cell0, q7F_zneg_005_cell1, q7F_zneg_005_cell2, q7F_zneg_005_cell3, q7F_zneg_005_cell4, q7F_zneg_005_cell5, q7F_zneg_005_cell6, q7F_zneg_005_cell7, q7F_zneg_005_cell8, q7F_zneg_005_cell9, q7F_zneg_005_cell10, q7F_zneg_005_cell11, q7F_zneg_005_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
