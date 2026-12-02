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

/-- Breakpoints of cells 702..714 of piece `zneg` (q = 7). -/
def q7F_zneg_054_b : List QF := [
  (-547, 160), (-273, 80), (-109, 32), (-17, 5),
  (-543, 160), (-271, 80), (-541, 160), (-27, 8),
  (-539, 160), (-269, 80), (-537, 160), (-67, 20),
  (-107, 32), (-267, 80)]

private theorem q7F_zneg_054_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-547, 160) (-273, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-273, 80) (-109, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-109, 32) (-17, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17, 5) (-543, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-543, 160) (-271, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-271, 80) (-541, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-541, 160) (-27, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 8) (-539, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-539, 160) (-269, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-269, 80) (-537, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-537, 160) (-67, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-67, 20) (-107, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_054_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-107, 32) (-267, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_054 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_054_b = true := by
  simp only [q7F_zneg_054_b, cellsOK, q7F_zneg_054_cell0, q7F_zneg_054_cell1, q7F_zneg_054_cell2, q7F_zneg_054_cell3, q7F_zneg_054_cell4, q7F_zneg_054_cell5, q7F_zneg_054_cell6, q7F_zneg_054_cell7, q7F_zneg_054_cell8, q7F_zneg_054_cell9, q7F_zneg_054_cell10, q7F_zneg_054_cell11, q7F_zneg_054_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 715..727 of piece `zneg` (q = 7). -/
def q7F_zneg_055_b : List QF := [
  (-267, 80), (-533, 160), (-133, 40), (-531, 160),
  (-53, 16), (-529, 160), (-33, 10), (-527, 160),
  (-263, 80), (-105, 32), (-131, 40), (-523, 160),
  (-261, 80), (-521, 160)]

private theorem q7F_zneg_055_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-267, 80) (-533, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-533, 160) (-133, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-133, 40) (-531, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-531, 160) (-53, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 16) (-529, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-529, 160) (-33, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 10) (-527, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-527, 160) (-263, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-263, 80) (-105, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-105, 32) (-131, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-131, 40) (-523, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-523, 160) (-261, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_055_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-261, 80) (-521, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_055 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_055_b = true := by
  simp only [q7F_zneg_055_b, cellsOK, q7F_zneg_055_cell0, q7F_zneg_055_cell1, q7F_zneg_055_cell2, q7F_zneg_055_cell3, q7F_zneg_055_cell4, q7F_zneg_055_cell5, q7F_zneg_055_cell6, q7F_zneg_055_cell7, q7F_zneg_055_cell8, q7F_zneg_055_cell9, q7F_zneg_055_cell10, q7F_zneg_055_cell11, q7F_zneg_055_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 728..740 of piece `zneg` (q = 7). -/
def q7F_zneg_056_b : List QF := [
  (-521, 160), (-13, 4), (-519, 160), (-259, 80),
  (-517, 160), (-129, 40), (-103, 32), (-257, 80),
  (-513, 160), (-16, 5), (-511, 160), (-51, 16),
  (-509, 160), (-127, 40)]

private theorem q7F_zneg_056_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-521, 160) (-13, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 4) (-519, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-519, 160) (-259, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-259, 80) (-517, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-517, 160) (-129, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-129, 40) (-103, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-103, 32) (-257, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-257, 80) (-513, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-513, 160) (-16, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-16, 5) (-511, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-511, 160) (-51, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 16) (-509, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_056_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-509, 160) (-127, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_056 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_056_b = true := by
  simp only [q7F_zneg_056_b, cellsOK, q7F_zneg_056_cell0, q7F_zneg_056_cell1, q7F_zneg_056_cell2, q7F_zneg_056_cell3, q7F_zneg_056_cell4, q7F_zneg_056_cell5, q7F_zneg_056_cell6, q7F_zneg_056_cell7, q7F_zneg_056_cell8, q7F_zneg_056_cell9, q7F_zneg_056_cell10, q7F_zneg_056_cell11, q7F_zneg_056_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 741..753 of piece `zneg` (q = 7). -/
def q7F_zneg_057_b : List QF := [
  (-127, 40), (-507, 160), (-253, 80), (-101, 32),
  (-63, 20), (-503, 160), (-251, 80), (-501, 160),
  (-25, 8), (-499, 160), (-249, 80), (-497, 160),
  (-31, 10), (-99, 32)]

private theorem q7F_zneg_057_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-127, 40) (-507, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-507, 160) (-253, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-253, 80) (-101, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-101, 32) (-63, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-63, 20) (-503, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-503, 160) (-251, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-251, 80) (-501, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-501, 160) (-25, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-25, 8) (-499, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-499, 160) (-249, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-249, 80) (-497, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-497, 160) (-31, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_057_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 10) (-99, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_057 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_057_b = true := by
  simp only [q7F_zneg_057_b, cellsOK, q7F_zneg_057_cell0, q7F_zneg_057_cell1, q7F_zneg_057_cell2, q7F_zneg_057_cell3, q7F_zneg_057_cell4, q7F_zneg_057_cell5, q7F_zneg_057_cell6, q7F_zneg_057_cell7, q7F_zneg_057_cell8, q7F_zneg_057_cell9, q7F_zneg_057_cell10, q7F_zneg_057_cell11, q7F_zneg_057_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 754..766 of piece `zneg` (q = 7). -/
def q7F_zneg_058_b : List QF := [
  (-99, 32), (-247, 80), (-493, 160), (-123, 40),
  (-491, 160), (-49, 16), (-489, 160), (-61, 20),
  (-487, 160), (-243, 80), (-97, 32), (-121, 40),
  (-483, 160), (-241, 80)]

private theorem q7F_zneg_058_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-99, 32) (-247, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-247, 80) (-493, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-493, 160) (-123, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-123, 40) (-491, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-491, 160) (-49, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 16) (-489, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-489, 160) (-61, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-61, 20) (-487, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-487, 160) (-243, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-243, 80) (-97, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-97, 32) (-121, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-121, 40) (-483, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_058_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-483, 160) (-241, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_058 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_058_b = true := by
  simp only [q7F_zneg_058_b, cellsOK, q7F_zneg_058_cell0, q7F_zneg_058_cell1, q7F_zneg_058_cell2, q7F_zneg_058_cell3, q7F_zneg_058_cell4, q7F_zneg_058_cell5, q7F_zneg_058_cell6, q7F_zneg_058_cell7, q7F_zneg_058_cell8, q7F_zneg_058_cell9, q7F_zneg_058_cell10, q7F_zneg_058_cell11, q7F_zneg_058_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 767..779 of piece `zneg` (q = 7). -/
def q7F_zneg_059_b : List QF := [
  (-241, 80), (-481, 160), (-3, 1), (-479, 160),
  (-239, 80), (-477, 160), (-119, 40), (-95, 32),
  (-237, 80), (-473, 160), (-59, 20), (-471, 160),
  (-47, 16), (-469, 160)]

private theorem q7F_zneg_059_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-241, 80) (-481, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-481, 160) (-3, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-3, 1) (-479, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-479, 160) (-239, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-239, 80) (-477, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-477, 160) (-119, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-119, 40) (-95, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-95, 32) (-237, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-237, 80) (-473, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-473, 160) (-59, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-59, 20) (-471, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-471, 160) (-47, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_059_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 16) (-469, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_059 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_059_b = true := by
  simp only [q7F_zneg_059_b, cellsOK, q7F_zneg_059_cell0, q7F_zneg_059_cell1, q7F_zneg_059_cell2, q7F_zneg_059_cell3, q7F_zneg_059_cell4, q7F_zneg_059_cell5, q7F_zneg_059_cell6, q7F_zneg_059_cell7, q7F_zneg_059_cell8, q7F_zneg_059_cell9, q7F_zneg_059_cell10, q7F_zneg_059_cell11, q7F_zneg_059_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
