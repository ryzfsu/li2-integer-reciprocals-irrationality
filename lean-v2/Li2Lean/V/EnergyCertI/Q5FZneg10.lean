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

/-- Breakpoints of cells 780..792 of piece `zneg` (q = 5). -/
def q5F_zneg_060_b : List QF := [
  (-5309, 2560), (-2649, 1280), (-5287, 2560), (-1319, 640),
  (-1053, 512), (-2627, 1280), (-5243, 2560), (-327, 160),
  (-5221, 2560), (-521, 256), (-5199, 2560), (-1297, 640),
  (-5177, 2560), (-2583, 1280)]

private theorem q5F_zneg_060_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5309, 2560) (-2649, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2649, 1280) (-5287, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5287, 2560) (-1319, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1319, 640) (-1053, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1053, 512) (-2627, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2627, 1280) (-5243, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5243, 2560) (-327, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-327, 160) (-5221, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5221, 2560) (-521, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-521, 256) (-5199, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5199, 2560) (-1297, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1297, 640) (-5177, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_060_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5177, 2560) (-2583, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_060 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_060_b = true := by
  simp only [q5F_zneg_060_b, cellsOK, q5F_zneg_060_cell0, q5F_zneg_060_cell1, q5F_zneg_060_cell2, q5F_zneg_060_cell3, q5F_zneg_060_cell4, q5F_zneg_060_cell5, q5F_zneg_060_cell6, q5F_zneg_060_cell7, q5F_zneg_060_cell8, q5F_zneg_060_cell9, q5F_zneg_060_cell10, q5F_zneg_060_cell11, q5F_zneg_060_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 793..805 of piece `zneg` (q = 5). -/
def q5F_zneg_061_b : List QF := [
  (-2583, 1280), (-1031, 512), (-643, 320), (-5133, 2560),
  (-2561, 1280), (-5111, 2560), (-255, 128), (-5089, 2560),
  (-2539, 1280), (-5067, 2560), (-79, 40), (-1009, 512),
  (-2517, 1280), (-5023, 2560)]

private theorem q5F_zneg_061_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2583, 1280) (-1031, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1031, 512) (-643, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-643, 320) (-5133, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5133, 2560) (-2561, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2561, 1280) (-5111, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5111, 2560) (-255, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-255, 128) (-5089, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5089, 2560) (-2539, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2539, 1280) (-5067, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5067, 2560) (-79, 40)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-79, 40) (-1009, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1009, 512) (-2517, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_061_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2517, 1280) (-5023, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_061 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_061_b = true := by
  simp only [q5F_zneg_061_b, cellsOK, q5F_zneg_061_cell0, q5F_zneg_061_cell1, q5F_zneg_061_cell2, q5F_zneg_061_cell3, q5F_zneg_061_cell4, q5F_zneg_061_cell5, q5F_zneg_061_cell6, q5F_zneg_061_cell7, q5F_zneg_061_cell8, q5F_zneg_061_cell9, q5F_zneg_061_cell10, q5F_zneg_061_cell11, q5F_zneg_061_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 806..818 of piece `zneg` (q = 5). -/
def q5F_zneg_062_b : List QF := [
  (-5023, 2560), (-1253, 640), (-5001, 2560), (-499, 256),
  (-4979, 2560), (-621, 320), (-4957, 2560), (-2473, 1280),
  (-987, 512), (-1231, 640), (-4913, 2560), (-2451, 1280),
  (-4891, 2560), (-61, 32)]

private theorem q5F_zneg_062_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5023, 2560) (-1253, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1253, 640) (-5001, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5001, 2560) (-499, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-499, 256) (-4979, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4979, 2560) (-621, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-621, 320) (-4957, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4957, 2560) (-2473, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2473, 1280) (-987, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-987, 512) (-1231, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1231, 640) (-4913, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4913, 2560) (-2451, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2451, 1280) (-4891, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_062_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4891, 2560) (-61, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_062 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_062_b = true := by
  simp only [q5F_zneg_062_b, cellsOK, q5F_zneg_062_cell0, q5F_zneg_062_cell1, q5F_zneg_062_cell2, q5F_zneg_062_cell3, q5F_zneg_062_cell4, q5F_zneg_062_cell5, q5F_zneg_062_cell6, q5F_zneg_062_cell7, q5F_zneg_062_cell8, q5F_zneg_062_cell9, q5F_zneg_062_cell10, q5F_zneg_062_cell11, q5F_zneg_062_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 819..831 of piece `zneg` (q = 5). -/
def q5F_zneg_063_b : List QF := [
  (-61, 32), (-4869, 2560), (-2429, 1280), (-4847, 2560),
  (-1209, 640), (-965, 512), (-2407, 1280), (-4803, 2560),
  (-599, 320), (-4781, 2560), (-477, 256), (-4759, 2560),
  (-1187, 640), (-4737, 2560)]

private theorem q5F_zneg_063_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-61, 32) (-4869, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4869, 2560) (-2429, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2429, 1280) (-4847, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4847, 2560) (-1209, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1209, 640) (-965, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-965, 512) (-2407, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2407, 1280) (-4803, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4803, 2560) (-599, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-599, 320) (-4781, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4781, 2560) (-477, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-477, 256) (-4759, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4759, 2560) (-1187, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_063_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1187, 640) (-4737, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_063 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_063_b = true := by
  simp only [q5F_zneg_063_b, cellsOK, q5F_zneg_063_cell0, q5F_zneg_063_cell1, q5F_zneg_063_cell2, q5F_zneg_063_cell3, q5F_zneg_063_cell4, q5F_zneg_063_cell5, q5F_zneg_063_cell6, q5F_zneg_063_cell7, q5F_zneg_063_cell8, q5F_zneg_063_cell9, q5F_zneg_063_cell10, q5F_zneg_063_cell11, q5F_zneg_063_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 832..844 of piece `zneg` (q = 5). -/
def q5F_zneg_064_b : List QF := [
  (-4737, 2560), (-2363, 1280), (-943, 512), (-147, 80),
  (-4693, 2560), (-2341, 1280), (-4671, 2560), (-233, 128),
  (-4649, 2560), (-2319, 1280), (-4627, 2560), (-577, 320),
  (-921, 512), (-2297, 1280)]

private theorem q5F_zneg_064_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4737, 2560) (-2363, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2363, 1280) (-943, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-943, 512) (-147, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-147, 80) (-4693, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4693, 2560) (-2341, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2341, 1280) (-4671, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4671, 2560) (-233, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-233, 128) (-4649, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4649, 2560) (-2319, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2319, 1280) (-4627, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4627, 2560) (-577, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-577, 320) (-921, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_064_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-921, 512) (-2297, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_064 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_064_b = true := by
  simp only [q5F_zneg_064_b, cellsOK, q5F_zneg_064_cell0, q5F_zneg_064_cell1, q5F_zneg_064_cell2, q5F_zneg_064_cell3, q5F_zneg_064_cell4, q5F_zneg_064_cell5, q5F_zneg_064_cell6, q5F_zneg_064_cell7, q5F_zneg_064_cell8, q5F_zneg_064_cell9, q5F_zneg_064_cell10, q5F_zneg_064_cell11, q5F_zneg_064_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 845..857 of piece `zneg` (q = 5). -/
def q5F_zneg_065_b : List QF := [
  (-2297, 1280), (-4583, 2560), (-1143, 640), (-4561, 2560),
  (-455, 256), (-4539, 2560), (-283, 160), (-4517, 2560),
  (-2253, 1280), (-899, 512), (-1121, 640), (-4473, 2560),
  (-2231, 1280), (-4451, 2560)]

private theorem q5F_zneg_065_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2297, 1280) (-4583, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4583, 2560) (-1143, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1143, 640) (-4561, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4561, 2560) (-455, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-455, 256) (-4539, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4539, 2560) (-283, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-283, 160) (-4517, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4517, 2560) (-2253, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2253, 1280) (-899, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-899, 512) (-1121, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1121, 640) (-4473, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4473, 2560) (-2231, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_065_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2231, 1280) (-4451, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_065 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_065_b = true := by
  simp only [q5F_zneg_065_b, cellsOK, q5F_zneg_065_cell0, q5F_zneg_065_cell1, q5F_zneg_065_cell2, q5F_zneg_065_cell3, q5F_zneg_065_cell4, q5F_zneg_065_cell5, q5F_zneg_065_cell6, q5F_zneg_065_cell7, q5F_zneg_065_cell8, q5F_zneg_065_cell9, q5F_zneg_065_cell10, q5F_zneg_065_cell11, q5F_zneg_065_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
