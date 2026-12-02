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

/-- Breakpoints of cells 156..168 of piece `zneg` (q = 7). -/
def q7F_zneg_012_b : List QF := [
  (-531, 80), (-2123, 320), (-1061, 160), (-2121, 320),
  (-53, 8), (-2119, 320), (-1059, 160), (-2117, 320),
  (-529, 80), (-423, 64), (-1057, 160), (-2113, 320),
  (-33, 5), (-2111, 320)]

private theorem q7F_zneg_012_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-531, 80) (-2123, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2123, 320) (-1061, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1061, 160) (-2121, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2121, 320) (-53, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 8) (-2119, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2119, 320) (-1059, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1059, 160) (-2117, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2117, 320) (-529, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-529, 80) (-423, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-423, 64) (-1057, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1057, 160) (-2113, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2113, 320) (-33, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_012_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 5) (-2111, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_012 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_012_b = true := by
  simp only [q7F_zneg_012_b, cellsOK, q7F_zneg_012_cell0, q7F_zneg_012_cell1, q7F_zneg_012_cell2, q7F_zneg_012_cell3, q7F_zneg_012_cell4, q7F_zneg_012_cell5, q7F_zneg_012_cell6, q7F_zneg_012_cell7, q7F_zneg_012_cell8, q7F_zneg_012_cell9, q7F_zneg_012_cell10, q7F_zneg_012_cell11, q7F_zneg_012_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 169..181 of piece `zneg` (q = 7). -/
def q7F_zneg_013_b : List QF := [
  (-2111, 320), (-211, 32), (-2109, 320), (-527, 80),
  (-2107, 320), (-1053, 160), (-421, 64), (-263, 40),
  (-2103, 320), (-1051, 160), (-2101, 320), (-105, 16),
  (-2099, 320), (-1049, 160)]

private theorem q7F_zneg_013_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2111, 320) (-211, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-211, 32) (-2109, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2109, 320) (-527, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-527, 80) (-2107, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2107, 320) (-1053, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1053, 160) (-421, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-421, 64) (-263, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-263, 40) (-2103, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2103, 320) (-1051, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1051, 160) (-2101, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2101, 320) (-105, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-105, 16) (-2099, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_013_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2099, 320) (-1049, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_013 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_013_b = true := by
  simp only [q7F_zneg_013_b, cellsOK, q7F_zneg_013_cell0, q7F_zneg_013_cell1, q7F_zneg_013_cell2, q7F_zneg_013_cell3, q7F_zneg_013_cell4, q7F_zneg_013_cell5, q7F_zneg_013_cell6, q7F_zneg_013_cell7, q7F_zneg_013_cell8, q7F_zneg_013_cell9, q7F_zneg_013_cell10, q7F_zneg_013_cell11, q7F_zneg_013_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 182..194 of piece `zneg` (q = 7). -/
def q7F_zneg_014_b : List QF := [
  (-1049, 160), (-2097, 320), (-131, 20), (-419, 64),
  (-1047, 160), (-2093, 320), (-523, 80), (-2091, 320),
  (-209, 32), (-2089, 320), (-261, 40), (-2087, 320),
  (-1043, 160), (-417, 64)]

private theorem q7F_zneg_014_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1049, 160) (-2097, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2097, 320) (-131, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-131, 20) (-419, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-419, 64) (-1047, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1047, 160) (-2093, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2093, 320) (-523, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-523, 80) (-2091, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2091, 320) (-209, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-209, 32) (-2089, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2089, 320) (-261, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-261, 40) (-2087, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2087, 320) (-1043, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_014_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1043, 160) (-417, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_014 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_014_b = true := by
  simp only [q7F_zneg_014_b, cellsOK, q7F_zneg_014_cell0, q7F_zneg_014_cell1, q7F_zneg_014_cell2, q7F_zneg_014_cell3, q7F_zneg_014_cell4, q7F_zneg_014_cell5, q7F_zneg_014_cell6, q7F_zneg_014_cell7, q7F_zneg_014_cell8, q7F_zneg_014_cell9, q7F_zneg_014_cell10, q7F_zneg_014_cell11, q7F_zneg_014_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 195..207 of piece `zneg` (q = 7). -/
def q7F_zneg_015_b : List QF := [
  (-417, 64), (-521, 80), (-2083, 320), (-1041, 160),
  (-2081, 320), (-13, 2), (-2079, 320), (-1039, 160),
  (-2077, 320), (-519, 80), (-1037, 160), (-259, 40),
  (-207, 32), (-517, 80)]

private theorem q7F_zneg_015_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-417, 64) (-521, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-521, 80) (-2083, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2083, 320) (-1041, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1041, 160) (-2081, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2081, 320) (-13, 2)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 2) (-2079, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2079, 320) (-1039, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1039, 160) (-2077, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2077, 320) (-519, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-519, 80) (-1037, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1037, 160) (-259, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-259, 40) (-207, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_015_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-207, 32) (-517, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_015 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_015_b = true := by
  simp only [q7F_zneg_015_b, cellsOK, q7F_zneg_015_cell0, q7F_zneg_015_cell1, q7F_zneg_015_cell2, q7F_zneg_015_cell3, q7F_zneg_015_cell4, q7F_zneg_015_cell5, q7F_zneg_015_cell6, q7F_zneg_015_cell7, q7F_zneg_015_cell8, q7F_zneg_015_cell9, q7F_zneg_015_cell10, q7F_zneg_015_cell11, q7F_zneg_015_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 208..220 of piece `zneg` (q = 7). -/
def q7F_zneg_016_b : List QF := [
  (-517, 80), (-2067, 320), (-1033, 160), (-413, 64),
  (-129, 20), (-2063, 320), (-1031, 160), (-2061, 320),
  (-103, 16), (-2059, 320), (-1029, 160), (-2057, 320),
  (-257, 40), (-411, 64)]

private theorem q7F_zneg_016_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-517, 80) (-2067, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2067, 320) (-1033, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1033, 160) (-413, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-413, 64) (-129, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-129, 20) (-2063, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2063, 320) (-1031, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1031, 160) (-2061, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2061, 320) (-103, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-103, 16) (-2059, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2059, 320) (-1029, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1029, 160) (-2057, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2057, 320) (-257, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_016_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-257, 40) (-411, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_016 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_016_b = true := by
  simp only [q7F_zneg_016_b, cellsOK, q7F_zneg_016_cell0, q7F_zneg_016_cell1, q7F_zneg_016_cell2, q7F_zneg_016_cell3, q7F_zneg_016_cell4, q7F_zneg_016_cell5, q7F_zneg_016_cell6, q7F_zneg_016_cell7, q7F_zneg_016_cell8, q7F_zneg_016_cell9, q7F_zneg_016_cell10, q7F_zneg_016_cell11, q7F_zneg_016_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 221..233 of piece `zneg` (q = 7). -/
def q7F_zneg_017_b : List QF := [
  (-411, 64), (-1027, 160), (-513, 80), (-205, 32),
  (-32, 5), (-1023, 160), (-511, 80), (-1021, 160),
  (-51, 8), (-1019, 160), (-509, 80), (-1017, 160),
  (-127, 20), (-203, 32)]

private theorem q7F_zneg_017_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-411, 64) (-1027, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1027, 160) (-513, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-513, 80) (-205, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-205, 32) (-32, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-32, 5) (-1023, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1023, 160) (-511, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-511, 80) (-1021, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1021, 160) (-51, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 8) (-1019, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1019, 160) (-509, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-509, 80) (-1017, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1017, 160) (-127, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_017_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-127, 20) (-203, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_017 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_017_b = true := by
  simp only [q7F_zneg_017_b, cellsOK, q7F_zneg_017_cell0, q7F_zneg_017_cell1, q7F_zneg_017_cell2, q7F_zneg_017_cell3, q7F_zneg_017_cell4, q7F_zneg_017_cell5, q7F_zneg_017_cell6, q7F_zneg_017_cell7, q7F_zneg_017_cell8, q7F_zneg_017_cell9, q7F_zneg_017_cell10, q7F_zneg_017_cell11, q7F_zneg_017_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
