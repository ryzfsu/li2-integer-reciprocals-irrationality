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

/-- Breakpoints of cells 78..90 of piece `zneg` (q = 7). -/
def q7F_zneg_006_b : List QF := [
  (-1101, 160), (-2201, 320), (-55, 8), (-2199, 320),
  (-1099, 160), (-2197, 320), (-549, 80), (-439, 64),
  (-1097, 160), (-2193, 320), (-137, 20), (-2191, 320),
  (-219, 32), (-2189, 320)]

private theorem q7F_zneg_006_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1101, 160) (-2201, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2201, 320) (-55, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-55, 8) (-2199, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2199, 320) (-1099, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1099, 160) (-2197, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2197, 320) (-549, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-549, 80) (-439, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-439, 64) (-1097, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1097, 160) (-2193, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2193, 320) (-137, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-137, 20) (-2191, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2191, 320) (-219, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_006_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-219, 32) (-2189, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_006 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_006_b = true := by
  simp only [q7F_zneg_006_b, cellsOK, q7F_zneg_006_cell0, q7F_zneg_006_cell1, q7F_zneg_006_cell2, q7F_zneg_006_cell3, q7F_zneg_006_cell4, q7F_zneg_006_cell5, q7F_zneg_006_cell6, q7F_zneg_006_cell7, q7F_zneg_006_cell8, q7F_zneg_006_cell9, q7F_zneg_006_cell10, q7F_zneg_006_cell11, q7F_zneg_006_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 91..103 of piece `zneg` (q = 7). -/
def q7F_zneg_007_b : List QF := [
  (-2189, 320), (-547, 80), (-2187, 320), (-1093, 160),
  (-437, 64), (-273, 40), (-2183, 320), (-1091, 160),
  (-2181, 320), (-109, 16), (-2179, 320), (-1089, 160),
  (-2177, 320), (-34, 5)]

private theorem q7F_zneg_007_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2189, 320) (-547, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-547, 80) (-2187, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2187, 320) (-1093, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1093, 160) (-437, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-437, 64) (-273, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-273, 40) (-2183, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2183, 320) (-1091, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1091, 160) (-2181, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2181, 320) (-109, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-109, 16) (-2179, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2179, 320) (-1089, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1089, 160) (-2177, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_007_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2177, 320) (-34, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_007 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_007_b = true := by
  simp only [q7F_zneg_007_b, cellsOK, q7F_zneg_007_cell0, q7F_zneg_007_cell1, q7F_zneg_007_cell2, q7F_zneg_007_cell3, q7F_zneg_007_cell4, q7F_zneg_007_cell5, q7F_zneg_007_cell6, q7F_zneg_007_cell7, q7F_zneg_007_cell8, q7F_zneg_007_cell9, q7F_zneg_007_cell10, q7F_zneg_007_cell11, q7F_zneg_007_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 104..116 of piece `zneg` (q = 7). -/
def q7F_zneg_008_b : List QF := [
  (-34, 5), (-435, 64), (-1087, 160), (-2173, 320),
  (-543, 80), (-2171, 320), (-217, 32), (-2169, 320),
  (-271, 40), (-2167, 320), (-1083, 160), (-433, 64),
  (-541, 80), (-2163, 320)]

private theorem q7F_zneg_008_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-34, 5) (-435, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-435, 64) (-1087, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1087, 160) (-2173, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2173, 320) (-543, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-543, 80) (-2171, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2171, 320) (-217, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-217, 32) (-2169, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2169, 320) (-271, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-271, 40) (-2167, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2167, 320) (-1083, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1083, 160) (-433, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-433, 64) (-541, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_008_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-541, 80) (-2163, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_008 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_008_b = true := by
  simp only [q7F_zneg_008_b, cellsOK, q7F_zneg_008_cell0, q7F_zneg_008_cell1, q7F_zneg_008_cell2, q7F_zneg_008_cell3, q7F_zneg_008_cell4, q7F_zneg_008_cell5, q7F_zneg_008_cell6, q7F_zneg_008_cell7, q7F_zneg_008_cell8, q7F_zneg_008_cell9, q7F_zneg_008_cell10, q7F_zneg_008_cell11, q7F_zneg_008_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 117..129 of piece `zneg` (q = 7). -/
def q7F_zneg_009_b : List QF := [
  (-2163, 320), (-1081, 160), (-2161, 320), (-27, 4),
  (-2159, 320), (-1079, 160), (-2157, 320), (-539, 80),
  (-431, 64), (-1077, 160), (-2153, 320), (-269, 40),
  (-2151, 320), (-215, 32)]

private theorem q7F_zneg_009_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2163, 320) (-1081, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1081, 160) (-2161, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2161, 320) (-27, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 4) (-2159, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2159, 320) (-1079, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1079, 160) (-2157, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2157, 320) (-539, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-539, 80) (-431, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-431, 64) (-1077, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1077, 160) (-2153, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2153, 320) (-269, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-269, 40) (-2151, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_009_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2151, 320) (-215, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_009 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_009_b = true := by
  simp only [q7F_zneg_009_b, cellsOK, q7F_zneg_009_cell0, q7F_zneg_009_cell1, q7F_zneg_009_cell2, q7F_zneg_009_cell3, q7F_zneg_009_cell4, q7F_zneg_009_cell5, q7F_zneg_009_cell6, q7F_zneg_009_cell7, q7F_zneg_009_cell8, q7F_zneg_009_cell9, q7F_zneg_009_cell10, q7F_zneg_009_cell11, q7F_zneg_009_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 130..142 of piece `zneg` (q = 7). -/
def q7F_zneg_010_b : List QF := [
  (-215, 32), (-2149, 320), (-537, 80), (-2147, 320),
  (-1073, 160), (-429, 64), (-67, 10), (-2143, 320),
  (-1071, 160), (-2141, 320), (-107, 16), (-2139, 320),
  (-1069, 160), (-2137, 320)]

private theorem q7F_zneg_010_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-215, 32) (-2149, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2149, 320) (-537, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-537, 80) (-2147, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2147, 320) (-1073, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1073, 160) (-429, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-429, 64) (-67, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-67, 10) (-2143, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2143, 320) (-1071, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1071, 160) (-2141, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2141, 320) (-107, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-107, 16) (-2139, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2139, 320) (-1069, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_010_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1069, 160) (-2137, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_010 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_010_b = true := by
  simp only [q7F_zneg_010_b, cellsOK, q7F_zneg_010_cell0, q7F_zneg_010_cell1, q7F_zneg_010_cell2, q7F_zneg_010_cell3, q7F_zneg_010_cell4, q7F_zneg_010_cell5, q7F_zneg_010_cell6, q7F_zneg_010_cell7, q7F_zneg_010_cell8, q7F_zneg_010_cell9, q7F_zneg_010_cell10, q7F_zneg_010_cell11, q7F_zneg_010_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 143..155 of piece `zneg` (q = 7). -/
def q7F_zneg_011_b : List QF := [
  (-2137, 320), (-267, 40), (-427, 64), (-1067, 160),
  (-2133, 320), (-533, 80), (-2131, 320), (-213, 32),
  (-2129, 320), (-133, 20), (-2127, 320), (-1063, 160),
  (-425, 64), (-531, 80)]

private theorem q7F_zneg_011_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2137, 320) (-267, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-267, 40) (-427, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-427, 64) (-1067, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1067, 160) (-2133, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2133, 320) (-533, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-533, 80) (-2131, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2131, 320) (-213, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-213, 32) (-2129, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2129, 320) (-133, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-133, 20) (-2127, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-2127, 320) (-1063, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1063, 160) (-425, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_011_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-425, 64) (-531, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_011 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_011_b = true := by
  simp only [q7F_zneg_011_b, cellsOK, q7F_zneg_011_cell0, q7F_zneg_011_cell1, q7F_zneg_011_cell2, q7F_zneg_011_cell3, q7F_zneg_011_cell4, q7F_zneg_011_cell5, q7F_zneg_011_cell6, q7F_zneg_011_cell7, q7F_zneg_011_cell8, q7F_zneg_011_cell9, q7F_zneg_011_cell10, q7F_zneg_011_cell11, q7F_zneg_011_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
