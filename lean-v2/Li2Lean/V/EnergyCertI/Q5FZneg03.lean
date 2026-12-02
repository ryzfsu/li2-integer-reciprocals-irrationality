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

/-- Breakpoints of cells 234..246 of piece `zneg` (q = 5). -/
def q5F_zneg_018_b : List QF := [
  (-2263, 512), (-1413, 320), (-11293, 2560), (-5641, 1280),
  (-11271, 2560), (-563, 128), (-11249, 2560), (-5619, 1280),
  (-11227, 2560), (-701, 160), (-2241, 512), (-5597, 1280),
  (-11183, 2560), (-2793, 640)]

private theorem q5F_zneg_018_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2263, 512) (-1413, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1413, 320) (-11293, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11293, 2560) (-5641, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5641, 1280) (-11271, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11271, 2560) (-563, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-563, 128) (-11249, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11249, 2560) (-5619, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5619, 1280) (-11227, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11227, 2560) (-701, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-701, 160) (-2241, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2241, 512) (-5597, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5597, 1280) (-11183, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_018_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11183, 2560) (-2793, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_018 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_018_b = true := by
  simp only [q5F_zneg_018_b, cellsOK, q5F_zneg_018_cell0, q5F_zneg_018_cell1, q5F_zneg_018_cell2, q5F_zneg_018_cell3, q5F_zneg_018_cell4, q5F_zneg_018_cell5, q5F_zneg_018_cell6, q5F_zneg_018_cell7, q5F_zneg_018_cell8, q5F_zneg_018_cell9, q5F_zneg_018_cell10, q5F_zneg_018_cell11, q5F_zneg_018_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 247..259 of piece `zneg` (q = 5). -/
def q5F_zneg_019_b : List QF := [
  (-2793, 640), (-11161, 2560), (-1115, 256), (-11139, 2560),
  (-1391, 320), (-11117, 2560), (-5553, 1280), (-2219, 512),
  (-2771, 640), (-11073, 2560), (-5531, 1280), (-11051, 2560),
  (-69, 16), (-11029, 2560)]

private theorem q5F_zneg_019_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2793, 640) (-11161, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11161, 2560) (-1115, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1115, 256) (-11139, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11139, 2560) (-1391, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1391, 320) (-11117, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11117, 2560) (-5553, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5553, 1280) (-2219, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2219, 512) (-2771, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2771, 640) (-11073, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11073, 2560) (-5531, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5531, 1280) (-11051, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11051, 2560) (-69, 16)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_019_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-69, 16) (-11029, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_019 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_019_b = true := by
  simp only [q5F_zneg_019_b, cellsOK, q5F_zneg_019_cell0, q5F_zneg_019_cell1, q5F_zneg_019_cell2, q5F_zneg_019_cell3, q5F_zneg_019_cell4, q5F_zneg_019_cell5, q5F_zneg_019_cell6, q5F_zneg_019_cell7, q5F_zneg_019_cell8, q5F_zneg_019_cell9, q5F_zneg_019_cell10, q5F_zneg_019_cell11, q5F_zneg_019_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 260..272 of piece `zneg` (q = 5). -/
def q5F_zneg_020_b : List QF := [
  (-11029, 2560), (-5509, 1280), (-11007, 2560), (-2749, 640),
  (-2197, 512), (-5487, 1280), (-10963, 2560), (-1369, 320),
  (-10941, 2560), (-1093, 256), (-10919, 2560), (-2727, 640),
  (-10897, 2560), (-5443, 1280)]

private theorem q5F_zneg_020_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11029, 2560) (-5509, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5509, 1280) (-11007, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11007, 2560) (-2749, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2749, 640) (-2197, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2197, 512) (-5487, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5487, 1280) (-10963, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10963, 2560) (-1369, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1369, 320) (-10941, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10941, 2560) (-1093, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1093, 256) (-10919, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10919, 2560) (-2727, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2727, 640) (-10897, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_020_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10897, 2560) (-5443, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_020 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_020_b = true := by
  simp only [q5F_zneg_020_b, cellsOK, q5F_zneg_020_cell0, q5F_zneg_020_cell1, q5F_zneg_020_cell2, q5F_zneg_020_cell3, q5F_zneg_020_cell4, q5F_zneg_020_cell5, q5F_zneg_020_cell6, q5F_zneg_020_cell7, q5F_zneg_020_cell8, q5F_zneg_020_cell9, q5F_zneg_020_cell10, q5F_zneg_020_cell11, q5F_zneg_020_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 273..285 of piece `zneg` (q = 5). -/
def q5F_zneg_021_b : List QF := [
  (-5443, 1280), (-2175, 512), (-679, 160), (-10853, 2560),
  (-5421, 1280), (-10831, 2560), (-541, 128), (-10809, 2560),
  (-5399, 1280), (-10787, 2560), (-1347, 320), (-2153, 512),
  (-5377, 1280), (-10743, 2560)]

private theorem q5F_zneg_021_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5443, 1280) (-2175, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2175, 512) (-679, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-679, 160) (-10853, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10853, 2560) (-5421, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5421, 1280) (-10831, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10831, 2560) (-541, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-541, 128) (-10809, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10809, 2560) (-5399, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5399, 1280) (-10787, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10787, 2560) (-1347, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1347, 320) (-2153, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2153, 512) (-5377, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_021_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5377, 1280) (-10743, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_021 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_021_b = true := by
  simp only [q5F_zneg_021_b, cellsOK, q5F_zneg_021_cell0, q5F_zneg_021_cell1, q5F_zneg_021_cell2, q5F_zneg_021_cell3, q5F_zneg_021_cell4, q5F_zneg_021_cell5, q5F_zneg_021_cell6, q5F_zneg_021_cell7, q5F_zneg_021_cell8, q5F_zneg_021_cell9, q5F_zneg_021_cell10, q5F_zneg_021_cell11, q5F_zneg_021_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 286..298 of piece `zneg` (q = 5). -/
def q5F_zneg_022_b : List QF := [
  (-10743, 2560), (-2683, 640), (-10721, 2560), (-1071, 256),
  (-10699, 2560), (-167, 40), (-10677, 2560), (-5333, 1280),
  (-2131, 512), (-2661, 640), (-10633, 2560), (-5311, 1280),
  (-10611, 2560), (-265, 64)]

private theorem q5F_zneg_022_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10743, 2560) (-2683, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2683, 640) (-10721, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10721, 2560) (-1071, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1071, 256) (-10699, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10699, 2560) (-167, 40)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-167, 40) (-10677, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10677, 2560) (-5333, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5333, 1280) (-2131, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2131, 512) (-2661, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2661, 640) (-10633, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10633, 2560) (-5311, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5311, 1280) (-10611, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_022_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10611, 2560) (-265, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_022 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_022_b = true := by
  simp only [q5F_zneg_022_b, cellsOK, q5F_zneg_022_cell0, q5F_zneg_022_cell1, q5F_zneg_022_cell2, q5F_zneg_022_cell3, q5F_zneg_022_cell4, q5F_zneg_022_cell5, q5F_zneg_022_cell6, q5F_zneg_022_cell7, q5F_zneg_022_cell8, q5F_zneg_022_cell9, q5F_zneg_022_cell10, q5F_zneg_022_cell11, q5F_zneg_022_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 299..311 of piece `zneg` (q = 5). -/
def q5F_zneg_023_b : List QF := [
  (-265, 64), (-10589, 2560), (-5289, 1280), (-10567, 2560),
  (-2639, 640), (-2109, 512), (-5267, 1280), (-10523, 2560),
  (-657, 160), (-10501, 2560), (-1049, 256), (-10479, 2560),
  (-2617, 640), (-10457, 2560)]

private theorem q5F_zneg_023_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-265, 64) (-10589, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10589, 2560) (-5289, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5289, 1280) (-10567, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10567, 2560) (-2639, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2639, 640) (-2109, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2109, 512) (-5267, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5267, 1280) (-10523, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10523, 2560) (-657, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-657, 160) (-10501, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10501, 2560) (-1049, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1049, 256) (-10479, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10479, 2560) (-2617, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_023_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2617, 640) (-10457, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_023 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_023_b = true := by
  simp only [q5F_zneg_023_b, cellsOK, q5F_zneg_023_cell0, q5F_zneg_023_cell1, q5F_zneg_023_cell2, q5F_zneg_023_cell3, q5F_zneg_023_cell4, q5F_zneg_023_cell5, q5F_zneg_023_cell6, q5F_zneg_023_cell7, q5F_zneg_023_cell8, q5F_zneg_023_cell9, q5F_zneg_023_cell10, q5F_zneg_023_cell11, q5F_zneg_023_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
