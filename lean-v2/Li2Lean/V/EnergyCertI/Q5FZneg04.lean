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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 312..324 of piece `zneg` (q = 5). -/
def q5F_zneg_024_b : List QF := [
  (-10457, 2560), (-5223, 1280), (-2087, 512), (-1303, 320),
  (-10413, 2560), (-5201, 1280), (-10391, 2560), (-519, 128),
  (-10369, 2560), (-5179, 1280), (-10347, 2560), (-323, 80),
  (-2065, 512), (-5157, 1280)]

private theorem q5F_zneg_024_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10457, 2560) (-5223, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5223, 1280) (-2087, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2087, 512) (-1303, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1303, 320) (-10413, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10413, 2560) (-5201, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5201, 1280) (-10391, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10391, 2560) (-519, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-519, 128) (-10369, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10369, 2560) (-5179, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5179, 1280) (-10347, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10347, 2560) (-323, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-323, 80) (-2065, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_024_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2065, 512) (-5157, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_024 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_024_b = true := by
  simp only [q5F_zneg_024_b, cellsOK, q5F_zneg_024_cell0, q5F_zneg_024_cell1, q5F_zneg_024_cell2, q5F_zneg_024_cell3, q5F_zneg_024_cell4, q5F_zneg_024_cell5, q5F_zneg_024_cell6, q5F_zneg_024_cell7, q5F_zneg_024_cell8, q5F_zneg_024_cell9, q5F_zneg_024_cell10, q5F_zneg_024_cell11, q5F_zneg_024_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 325..337 of piece `zneg` (q = 5). -/
def q5F_zneg_025_b : List QF := [
  (-5157, 1280), (-10303, 2560), (-2573, 640), (-10281, 2560),
  (-1027, 256), (-10259, 2560), (-1281, 320), (-10237, 2560),
  (-5113, 1280), (-2043, 512), (-2551, 640), (-10193, 2560),
  (-5091, 1280), (-10171, 2560)]

private theorem q5F_zneg_025_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5157, 1280) (-10303, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10303, 2560) (-2573, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2573, 640) (-10281, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10281, 2560) (-1027, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1027, 256) (-10259, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10259, 2560) (-1281, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1281, 320) (-10237, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10237, 2560) (-5113, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5113, 1280) (-2043, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2043, 512) (-2551, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2551, 640) (-10193, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10193, 2560) (-5091, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_025_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5091, 1280) (-10171, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_025 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_025_b = true := by
  simp only [q5F_zneg_025_b, cellsOK, q5F_zneg_025_cell0, q5F_zneg_025_cell1, q5F_zneg_025_cell2, q5F_zneg_025_cell3, q5F_zneg_025_cell4, q5F_zneg_025_cell5, q5F_zneg_025_cell6, q5F_zneg_025_cell7, q5F_zneg_025_cell8, q5F_zneg_025_cell9, q5F_zneg_025_cell10, q5F_zneg_025_cell11, q5F_zneg_025_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 338..350 of piece `zneg` (q = 5). -/
def q5F_zneg_026_b : List QF := [
  (-10171, 2560), (-127, 32), (-10149, 2560), (-5069, 1280),
  (-10127, 2560), (-2529, 640), (-2021, 512), (-5047, 1280),
  (-10083, 2560), (-1259, 320), (-10061, 2560), (-1005, 256),
  (-10039, 2560), (-2507, 640)]

private theorem q5F_zneg_026_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10171, 2560) (-127, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-127, 32) (-10149, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10149, 2560) (-5069, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5069, 1280) (-10127, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10127, 2560) (-2529, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2529, 640) (-2021, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2021, 512) (-5047, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5047, 1280) (-10083, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10083, 2560) (-1259, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1259, 320) (-10061, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10061, 2560) (-1005, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1005, 256) (-10039, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_026_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10039, 2560) (-2507, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_026 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_026_b = true := by
  simp only [q5F_zneg_026_b, cellsOK, q5F_zneg_026_cell0, q5F_zneg_026_cell1, q5F_zneg_026_cell2, q5F_zneg_026_cell3, q5F_zneg_026_cell4, q5F_zneg_026_cell5, q5F_zneg_026_cell6, q5F_zneg_026_cell7, q5F_zneg_026_cell8, q5F_zneg_026_cell9, q5F_zneg_026_cell10, q5F_zneg_026_cell11, q5F_zneg_026_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 351..363 of piece `zneg` (q = 5). -/
def q5F_zneg_027_b : List QF := [
  (-2507, 640), (-10017, 2560), (-5003, 1280), (-1999, 512),
  (-39, 10), (-9973, 2560), (-4981, 1280), (-9951, 2560),
  (-497, 128), (-9929, 2560), (-4959, 1280), (-9907, 2560),
  (-1237, 320), (-1977, 512)]

private theorem q5F_zneg_027_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2507, 640) (-10017, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10017, 2560) (-5003, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5003, 1280) (-1999, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1999, 512) (-39, 10)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-39, 10) (-9973, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9973, 2560) (-4981, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4981, 1280) (-9951, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9951, 2560) (-497, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-497, 128) (-9929, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9929, 2560) (-4959, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4959, 1280) (-9907, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9907, 2560) (-1237, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_027_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1237, 320) (-1977, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_027 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_027_b = true := by
  simp only [q5F_zneg_027_b, cellsOK, q5F_zneg_027_cell0, q5F_zneg_027_cell1, q5F_zneg_027_cell2, q5F_zneg_027_cell3, q5F_zneg_027_cell4, q5F_zneg_027_cell5, q5F_zneg_027_cell6, q5F_zneg_027_cell7, q5F_zneg_027_cell8, q5F_zneg_027_cell9, q5F_zneg_027_cell10, q5F_zneg_027_cell11, q5F_zneg_027_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 364..376 of piece `zneg` (q = 5). -/
def q5F_zneg_028_b : List QF := [
  (-1977, 512), (-4937, 1280), (-9863, 2560), (-2463, 640),
  (-9841, 2560), (-983, 256), (-9819, 2560), (-613, 160),
  (-9797, 2560), (-4893, 1280), (-1955, 512), (-2441, 640),
  (-9753, 2560), (-4871, 1280)]

private theorem q5F_zneg_028_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1977, 512) (-4937, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4937, 1280) (-9863, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9863, 2560) (-2463, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2463, 640) (-9841, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9841, 2560) (-983, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-983, 256) (-9819, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9819, 2560) (-613, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-613, 160) (-9797, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9797, 2560) (-4893, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4893, 1280) (-1955, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1955, 512) (-2441, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2441, 640) (-9753, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_028_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9753, 2560) (-4871, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_028 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_028_b = true := by
  simp only [q5F_zneg_028_b, cellsOK, q5F_zneg_028_cell0, q5F_zneg_028_cell1, q5F_zneg_028_cell2, q5F_zneg_028_cell3, q5F_zneg_028_cell4, q5F_zneg_028_cell5, q5F_zneg_028_cell6, q5F_zneg_028_cell7, q5F_zneg_028_cell8, q5F_zneg_028_cell9, q5F_zneg_028_cell10, q5F_zneg_028_cell11, q5F_zneg_028_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 377..389 of piece `zneg` (q = 5). -/
def q5F_zneg_029_b : List QF := [
  (-4871, 1280), (-9731, 2560), (-243, 64), (-9709, 2560),
  (-4849, 1280), (-9687, 2560), (-2419, 640), (-1933, 512),
  (-4827, 1280), (-9643, 2560), (-301, 80), (-9621, 2560),
  (-961, 256), (-9599, 2560)]

private theorem q5F_zneg_029_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4871, 1280) (-9731, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9731, 2560) (-243, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-243, 64) (-9709, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9709, 2560) (-4849, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4849, 1280) (-9687, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9687, 2560) (-2419, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2419, 640) (-1933, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1933, 512) (-4827, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4827, 1280) (-9643, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9643, 2560) (-301, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-301, 80) (-9621, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-9621, 2560) (-961, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_029_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-961, 256) (-9599, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_029 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_029_b = true := by
  simp only [q5F_zneg_029_b, cellsOK, q5F_zneg_029_cell0, q5F_zneg_029_cell1, q5F_zneg_029_cell2, q5F_zneg_029_cell3, q5F_zneg_029_cell4, q5F_zneg_029_cell5, q5F_zneg_029_cell6, q5F_zneg_029_cell7, q5F_zneg_029_cell8, q5F_zneg_029_cell9, q5F_zneg_029_cell10, q5F_zneg_029_cell11, q5F_zneg_029_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
