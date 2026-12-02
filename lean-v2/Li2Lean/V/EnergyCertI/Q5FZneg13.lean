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

/-- Breakpoints of cells 1014..1026 of piece `zneg` (q = 5). -/
def q5F_zneg_078_b : List QF := [
  (-547, 512), (-681, 640), (-2713, 2560), (-1351, 1280),
  (-2691, 2560), (-67, 64), (-2669, 2560), (-1329, 1280),
  (-2647, 2560), (-659, 640), (-525, 512), (-1307, 1280),
  (-2603, 2560), (-81, 80)]

private theorem q5F_zneg_078_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-547, 512) (-681, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-681, 640) (-2713, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2713, 2560) (-1351, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1351, 1280) (-2691, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2691, 2560) (-67, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-67, 64) (-2669, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2669, 2560) (-1329, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1329, 1280) (-2647, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2647, 2560) (-659, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-659, 640) (-525, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-525, 512) (-1307, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1307, 1280) (-2603, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_078_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2603, 2560) (-81, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_078 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_078_b = true := by
  simp only [q5F_zneg_078_b, cellsOK, q5F_zneg_078_cell0, q5F_zneg_078_cell1, q5F_zneg_078_cell2, q5F_zneg_078_cell3, q5F_zneg_078_cell4, q5F_zneg_078_cell5, q5F_zneg_078_cell6, q5F_zneg_078_cell7, q5F_zneg_078_cell8, q5F_zneg_078_cell9, q5F_zneg_078_cell10, q5F_zneg_078_cell11, q5F_zneg_078_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1027..1039 of piece `zneg` (q = 5). -/
def q5F_zneg_079_b : List QF := [
  (-81, 80), (-2581, 2560), (-257, 256), (-2559, 2560),
  (-637, 640), (-2537, 2560), (-1263, 1280), (-503, 512),
  (-313, 320), (-2493, 2560), (-1241, 1280), (-2471, 2560),
  (-123, 128), (-2449, 2560)]

private theorem q5F_zneg_079_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-81, 80) (-2581, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2581, 2560) (-257, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-257, 256) (-2559, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2559, 2560) (-637, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-637, 640) (-2537, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2537, 2560) (-1263, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1263, 1280) (-503, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-503, 512) (-313, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-313, 320) (-2493, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2493, 2560) (-1241, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1241, 1280) (-2471, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2471, 2560) (-123, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_079_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-123, 128) (-2449, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_079 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_079_b = true := by
  simp only [q5F_zneg_079_b, cellsOK, q5F_zneg_079_cell0, q5F_zneg_079_cell1, q5F_zneg_079_cell2, q5F_zneg_079_cell3, q5F_zneg_079_cell4, q5F_zneg_079_cell5, q5F_zneg_079_cell6, q5F_zneg_079_cell7, q5F_zneg_079_cell8, q5F_zneg_079_cell9, q5F_zneg_079_cell10, q5F_zneg_079_cell11, q5F_zneg_079_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1040..1052 of piece `zneg` (q = 5). -/
def q5F_zneg_080_b : List QF := [
  (-2449, 2560), (-1219, 1280), (-2427, 2560), (-151, 160),
  (-481, 512), (-1197, 1280), (-2383, 2560), (-593, 640),
  (-2361, 2560), (-235, 256), (-2339, 2560), (-291, 320),
  (-2317, 2560), (-1153, 1280)]

private theorem q5F_zneg_080_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2449, 2560) (-1219, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1219, 1280) (-2427, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2427, 2560) (-151, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-151, 160) (-481, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-481, 512) (-1197, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1197, 1280) (-2383, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2383, 2560) (-593, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-593, 640) (-2361, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2361, 2560) (-235, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-235, 256) (-2339, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2339, 2560) (-291, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-291, 320) (-2317, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_080_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2317, 2560) (-1153, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_080 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_080_b = true := by
  simp only [q5F_zneg_080_b, cellsOK, q5F_zneg_080_cell0, q5F_zneg_080_cell1, q5F_zneg_080_cell2, q5F_zneg_080_cell3, q5F_zneg_080_cell4, q5F_zneg_080_cell5, q5F_zneg_080_cell6, q5F_zneg_080_cell7, q5F_zneg_080_cell8, q5F_zneg_080_cell9, q5F_zneg_080_cell10, q5F_zneg_080_cell11, q5F_zneg_080_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1053..1065 of piece `zneg` (q = 5). -/
def q5F_zneg_081_b : List QF := [
  (-1153, 1280), (-459, 512), (-571, 640), (-2273, 2560),
  (-1131, 1280), (-2251, 2560), (-7, 8), (-2229, 2560),
  (-1109, 1280), (-2207, 2560), (-549, 640), (-437, 512),
  (-1087, 1280), (-2163, 2560)]

private theorem q5F_zneg_081_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1153, 1280) (-459, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-459, 512) (-571, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-571, 640) (-2273, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2273, 2560) (-1131, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1131, 1280) (-2251, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2251, 2560) (-7, 8)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-7, 8) (-2229, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2229, 2560) (-1109, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1109, 1280) (-2207, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2207, 2560) (-549, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-549, 640) (-437, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-437, 512) (-1087, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_081_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1087, 1280) (-2163, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_081 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_081_b = true := by
  simp only [q5F_zneg_081_b, cellsOK, q5F_zneg_081_cell0, q5F_zneg_081_cell1, q5F_zneg_081_cell2, q5F_zneg_081_cell3, q5F_zneg_081_cell4, q5F_zneg_081_cell5, q5F_zneg_081_cell6, q5F_zneg_081_cell7, q5F_zneg_081_cell8, q5F_zneg_081_cell9, q5F_zneg_081_cell10, q5F_zneg_081_cell11, q5F_zneg_081_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1066..1078 of piece `zneg` (q = 5). -/
def q5F_zneg_082_b : List QF := [
  (-2163, 2560), (-269, 320), (-2141, 2560), (-213, 256),
  (-2119, 2560), (-527, 640), (-2097, 2560), (-1043, 1280),
  (-415, 512), (-129, 160), (-2053, 2560), (-1021, 1280),
  (-2031, 2560), (-101, 128)]

private theorem q5F_zneg_082_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2163, 2560) (-269, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-269, 320) (-2141, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2141, 2560) (-213, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-213, 256) (-2119, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2119, 2560) (-527, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-527, 640) (-2097, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2097, 2560) (-1043, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1043, 1280) (-415, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-415, 512) (-129, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-129, 160) (-2053, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2053, 2560) (-1021, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1021, 1280) (-2031, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_082_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2031, 2560) (-101, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_082 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_082_b = true := by
  simp only [q5F_zneg_082_b, cellsOK, q5F_zneg_082_cell0, q5F_zneg_082_cell1, q5F_zneg_082_cell2, q5F_zneg_082_cell3, q5F_zneg_082_cell4, q5F_zneg_082_cell5, q5F_zneg_082_cell6, q5F_zneg_082_cell7, q5F_zneg_082_cell8, q5F_zneg_082_cell9, q5F_zneg_082_cell10, q5F_zneg_082_cell11, q5F_zneg_082_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1079..1091 of piece `zneg` (q = 5). -/
def q5F_zneg_083_b : List QF := [
  (-101, 128), (-2009, 2560), (-999, 1280), (-1987, 2560),
  (-247, 320), (-393, 512), (-977, 1280), (-1943, 2560),
  (-483, 640), (-1921, 2560), (-191, 256), (-1899, 2560),
  (-59, 80), (-1877, 2560)]

private theorem q5F_zneg_083_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-101, 128) (-2009, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2009, 2560) (-999, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-999, 1280) (-1987, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1987, 2560) (-247, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-247, 320) (-393, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-393, 512) (-977, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-977, 1280) (-1943, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1943, 2560) (-483, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-483, 640) (-1921, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1921, 2560) (-191, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-191, 256) (-1899, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1899, 2560) (-59, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_083_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-59, 80) (-1877, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_083 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_083_b = true := by
  simp only [q5F_zneg_083_b, cellsOK, q5F_zneg_083_cell0, q5F_zneg_083_cell1, q5F_zneg_083_cell2, q5F_zneg_083_cell3, q5F_zneg_083_cell4, q5F_zneg_083_cell5, q5F_zneg_083_cell6, q5F_zneg_083_cell7, q5F_zneg_083_cell8, q5F_zneg_083_cell9, q5F_zneg_083_cell10, q5F_zneg_083_cell11, q5F_zneg_083_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
