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

/-- Breakpoints of cells 0..12 of piece `zneg` (q = 5). -/
def q5F_zneg_000_b : List QF := [
  (-5, 1), (-204789, 40960), (-102389, 20480), (-204767, 40960),
  (-51189, 10240), (-102367, 20480), (-25589, 5120), (-20469, 4096),
  (-51167, 10240), (-102323, 20480), (-12789, 2560), (-102301, 20480),
  (-10229, 2048), (-102279, 20480)]

private theorem q5F_zneg_000_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5, 1) (-204789, 40960)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-204789, 40960) (-102389, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102389, 20480) (-204767, 40960)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-204767, 40960) (-51189, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51189, 10240) (-102367, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102367, 20480) (-25589, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25589, 5120) (-20469, 4096)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-20469, 4096) (-51167, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51167, 10240) (-102323, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102323, 20480) (-12789, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12789, 2560) (-102301, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102301, 20480) (-10229, 2048)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_000_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10229, 2048) (-102279, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_000 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_000_b = true := by
  simp only [q5F_zneg_000_b, cellsOK, q5F_zneg_000_cell0, q5F_zneg_000_cell1, q5F_zneg_000_cell2, q5F_zneg_000_cell3, q5F_zneg_000_cell4, q5F_zneg_000_cell5, q5F_zneg_000_cell6, q5F_zneg_000_cell7, q5F_zneg_000_cell8, q5F_zneg_000_cell9, q5F_zneg_000_cell10, q5F_zneg_000_cell11, q5F_zneg_000_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 13..25 of piece `zneg` (q = 5). -/
def q5F_zneg_001_b : List QF := [
  (-102279, 20480), (-25567, 5120), (-102257, 20480), (-51123, 10240),
  (-20447, 4096), (-6389, 1280), (-102213, 20480), (-51101, 10240),
  (-5109, 1024), (-51079, 10240), (-12767, 2560), (-51057, 10240),
  (-25523, 5120), (-10207, 2048)]

private theorem q5F_zneg_001_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102279, 20480) (-25567, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25567, 5120) (-102257, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102257, 20480) (-51123, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51123, 10240) (-20447, 4096)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-20447, 4096) (-6389, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-6389, 1280) (-102213, 20480)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-102213, 20480) (-51101, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51101, 10240) (-5109, 1024)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5109, 1024) (-51079, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51079, 10240) (-12767, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12767, 2560) (-51057, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51057, 10240) (-25523, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_001_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25523, 5120) (-10207, 2048)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_001 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_001_b = true := by
  simp only [q5F_zneg_001_b, cellsOK, q5F_zneg_001_cell0, q5F_zneg_001_cell1, q5F_zneg_001_cell2, q5F_zneg_001_cell3, q5F_zneg_001_cell4, q5F_zneg_001_cell5, q5F_zneg_001_cell6, q5F_zneg_001_cell7, q5F_zneg_001_cell8, q5F_zneg_001_cell9, q5F_zneg_001_cell10, q5F_zneg_001_cell11, q5F_zneg_001_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 26..38 of piece `zneg` (q = 5). -/
def q5F_zneg_002_b : List QF := [
  (-10207, 2048), (-3189, 640), (-51013, 10240), (-25501, 5120),
  (-50991, 10240), (-2549, 512), (-50969, 10240), (-25479, 5120),
  (-50947, 10240), (-6367, 1280), (-10185, 2048), (-25457, 5120),
  (-50903, 10240), (-12723, 2560)]

private theorem q5F_zneg_002_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10207, 2048) (-3189, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3189, 640) (-51013, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-51013, 10240) (-25501, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25501, 5120) (-50991, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50991, 10240) (-2549, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2549, 512) (-50969, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50969, 10240) (-25479, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25479, 5120) (-50947, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50947, 10240) (-6367, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-6367, 1280) (-10185, 2048)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10185, 2048) (-25457, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25457, 5120) (-50903, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_002_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50903, 10240) (-12723, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_002 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_002_b = true := by
  simp only [q5F_zneg_002_b, cellsOK, q5F_zneg_002_cell0, q5F_zneg_002_cell1, q5F_zneg_002_cell2, q5F_zneg_002_cell3, q5F_zneg_002_cell4, q5F_zneg_002_cell5, q5F_zneg_002_cell6, q5F_zneg_002_cell7, q5F_zneg_002_cell8, q5F_zneg_002_cell9, q5F_zneg_002_cell10, q5F_zneg_002_cell11, q5F_zneg_002_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 39..51 of piece `zneg` (q = 5). -/
def q5F_zneg_003_b : List QF := [
  (-12723, 2560), (-50881, 10240), (-5087, 1024), (-50859, 10240),
  (-1589, 320), (-50837, 10240), (-25413, 5120), (-12701, 2560),
  (-25391, 5120), (-50771, 10240), (-1269, 256), (-50749, 10240),
  (-25369, 5120), (-50727, 10240)]

private theorem q5F_zneg_003_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12723, 2560) (-50881, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50881, 10240) (-5087, 1024)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5087, 1024) (-50859, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50859, 10240) (-1589, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1589, 320) (-50837, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50837, 10240) (-25413, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25413, 5120) (-12701, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12701, 2560) (-25391, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25391, 5120) (-50771, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50771, 10240) (-1269, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1269, 256) (-50749, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50749, 10240) (-25369, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_003_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25369, 5120) (-50727, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_003 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_003_b = true := by
  simp only [q5F_zneg_003_b, cellsOK, q5F_zneg_003_cell0, q5F_zneg_003_cell1, q5F_zneg_003_cell2, q5F_zneg_003_cell3, q5F_zneg_003_cell4, q5F_zneg_003_cell5, q5F_zneg_003_cell6, q5F_zneg_003_cell7, q5F_zneg_003_cell8, q5F_zneg_003_cell9, q5F_zneg_003_cell10, q5F_zneg_003_cell11, q5F_zneg_003_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 52..64 of piece `zneg` (q = 5). -/
def q5F_zneg_004_b : List QF := [
  (-50727, 10240), (-12679, 2560), (-10141, 2048), (-25347, 5120),
  (-50683, 10240), (-3167, 640), (-50661, 10240), (-5065, 1024),
  (-12657, 2560), (-25303, 5120), (-6323, 1280), (-25281, 5120),
  (-2527, 512), (-25259, 5120)]

private theorem q5F_zneg_004_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50727, 10240) (-12679, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12679, 2560) (-10141, 2048)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-10141, 2048) (-25347, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25347, 5120) (-50683, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50683, 10240) (-3167, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3167, 640) (-50661, 10240)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-50661, 10240) (-5065, 1024)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5065, 1024) (-12657, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12657, 2560) (-25303, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25303, 5120) (-6323, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-6323, 1280) (-25281, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25281, 5120) (-2527, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_004_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2527, 512) (-25259, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_004 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_004_b = true := by
  simp only [q5F_zneg_004_b, cellsOK, q5F_zneg_004_cell0, q5F_zneg_004_cell1, q5F_zneg_004_cell2, q5F_zneg_004_cell3, q5F_zneg_004_cell4, q5F_zneg_004_cell5, q5F_zneg_004_cell6, q5F_zneg_004_cell7, q5F_zneg_004_cell8, q5F_zneg_004_cell9, q5F_zneg_004_cell10, q5F_zneg_004_cell11, q5F_zneg_004_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 65..77 of piece `zneg` (q = 5). -/
def q5F_zneg_005_b : List QF := [
  (-25259, 5120), (-789, 160), (-25237, 5120), (-12613, 2560),
  (-5043, 1024), (-6301, 1280), (-25193, 5120), (-12591, 2560),
  (-25171, 5120), (-629, 128), (-25149, 5120), (-12569, 2560),
  (-25127, 5120), (-6279, 1280)]

private theorem q5F_zneg_005_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25259, 5120) (-789, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-789, 160) (-25237, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25237, 5120) (-12613, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12613, 2560) (-5043, 1024)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5043, 1024) (-6301, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-6301, 1280) (-25193, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25193, 5120) (-12591, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12591, 2560) (-25171, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25171, 5120) (-629, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-629, 128) (-25149, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25149, 5120) (-12569, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12569, 2560) (-25127, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_005_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-25127, 5120) (-6279, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_005 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_005_b = true := by
  simp only [q5F_zneg_005_b, cellsOK, q5F_zneg_005_cell0, q5F_zneg_005_cell1, q5F_zneg_005_cell2, q5F_zneg_005_cell3, q5F_zneg_005_cell4, q5F_zneg_005_cell5, q5F_zneg_005_cell6, q5F_zneg_005_cell7, q5F_zneg_005_cell8, q5F_zneg_005_cell9, q5F_zneg_005_cell10, q5F_zneg_005_cell11, q5F_zneg_005_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
