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

/-- Breakpoints of cells 936..948 of piece `zneg` (q = 7). -/
def q7F_zneg_072_b : List QF := [
  (-313, 160), (-39, 20), (-311, 160), (-31, 16),
  (-309, 160), (-77, 40), (-307, 160), (-153, 80),
  (-61, 32), (-19, 10), (-303, 160), (-151, 80),
  (-301, 160), (-15, 8)]

private theorem q7F_zneg_072_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-313, 160) (-39, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 20) (-311, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-311, 160) (-31, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 16) (-309, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-309, 160) (-77, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-77, 40) (-307, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-307, 160) (-153, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-153, 80) (-61, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-61, 32) (-19, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-19, 10) (-303, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-303, 160) (-151, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-151, 80) (-301, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_072_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-301, 160) (-15, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_072 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_072_b = true := by
  simp only [q7F_zneg_072_b, cellsOK, q7F_zneg_072_cell0, q7F_zneg_072_cell1, q7F_zneg_072_cell2, q7F_zneg_072_cell3, q7F_zneg_072_cell4, q7F_zneg_072_cell5, q7F_zneg_072_cell6, q7F_zneg_072_cell7, q7F_zneg_072_cell8, q7F_zneg_072_cell9, q7F_zneg_072_cell10, q7F_zneg_072_cell11, q7F_zneg_072_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 949..961 of piece `zneg` (q = 7). -/
def q7F_zneg_073_b : List QF := [
  (-15, 8), (-299, 160), (-149, 80), (-297, 160),
  (-37, 20), (-59, 32), (-147, 80), (-293, 160),
  (-73, 40), (-291, 160), (-29, 16), (-289, 160),
  (-9, 5), (-287, 160)]

private theorem q7F_zneg_073_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-15, 8) (-299, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-299, 160) (-149, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-149, 80) (-297, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-297, 160) (-37, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-37, 20) (-59, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-59, 32) (-147, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-147, 80) (-293, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-293, 160) (-73, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-73, 40) (-291, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-291, 160) (-29, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-29, 16) (-289, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-289, 160) (-9, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_073_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-9, 5) (-287, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_073 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_073_b = true := by
  simp only [q7F_zneg_073_b, cellsOK, q7F_zneg_073_cell0, q7F_zneg_073_cell1, q7F_zneg_073_cell2, q7F_zneg_073_cell3, q7F_zneg_073_cell4, q7F_zneg_073_cell5, q7F_zneg_073_cell6, q7F_zneg_073_cell7, q7F_zneg_073_cell8, q7F_zneg_073_cell9, q7F_zneg_073_cell10, q7F_zneg_073_cell11, q7F_zneg_073_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 962..974 of piece `zneg` (q = 7). -/
def q7F_zneg_074_b : List QF := [
  (-287, 160), (-143, 80), (-57, 32), (-71, 40),
  (-283, 160), (-141, 80), (-281, 160), (-7, 4),
  (-279, 160), (-139, 80), (-277, 160), (-69, 40),
  (-55, 32), (-137, 80)]

private theorem q7F_zneg_074_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-287, 160) (-143, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-143, 80) (-57, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-57, 32) (-71, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-71, 40) (-283, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-283, 160) (-141, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-141, 80) (-281, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-281, 160) (-7, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-7, 4) (-279, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-279, 160) (-139, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-139, 80) (-277, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-277, 160) (-69, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-69, 40) (-55, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_074_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-55, 32) (-137, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_074 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_074_b = true := by
  simp only [q7F_zneg_074_b, cellsOK, q7F_zneg_074_cell0, q7F_zneg_074_cell1, q7F_zneg_074_cell2, q7F_zneg_074_cell3, q7F_zneg_074_cell4, q7F_zneg_074_cell5, q7F_zneg_074_cell6, q7F_zneg_074_cell7, q7F_zneg_074_cell8, q7F_zneg_074_cell9, q7F_zneg_074_cell10, q7F_zneg_074_cell11, q7F_zneg_074_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 975..987 of piece `zneg` (q = 7). -/
def q7F_zneg_075_b : List QF := [
  (-137, 80), (-273, 160), (-17, 10), (-271, 160),
  (-27, 16), (-269, 160), (-67, 40), (-267, 160),
  (-133, 80), (-53, 32), (-33, 20), (-263, 160),
  (-131, 80), (-261, 160)]

private theorem q7F_zneg_075_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-137, 80) (-273, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-273, 160) (-17, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-17, 10) (-271, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-271, 160) (-27, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-27, 16) (-269, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-269, 160) (-67, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-67, 40) (-267, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-267, 160) (-133, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-133, 80) (-53, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 32) (-33, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-33, 20) (-263, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-263, 160) (-131, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_075_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-131, 80) (-261, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_075 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_075_b = true := by
  simp only [q7F_zneg_075_b, cellsOK, q7F_zneg_075_cell0, q7F_zneg_075_cell1, q7F_zneg_075_cell2, q7F_zneg_075_cell3, q7F_zneg_075_cell4, q7F_zneg_075_cell5, q7F_zneg_075_cell6, q7F_zneg_075_cell7, q7F_zneg_075_cell8, q7F_zneg_075_cell9, q7F_zneg_075_cell10, q7F_zneg_075_cell11, q7F_zneg_075_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 988..1000 of piece `zneg` (q = 7). -/
def q7F_zneg_076_b : List QF := [
  (-261, 160), (-13, 8), (-259, 160), (-129, 80),
  (-257, 160), (-8, 5), (-51, 32), (-127, 80),
  (-253, 160), (-63, 40), (-251, 160), (-25, 16),
  (-249, 160), (-31, 20)]

private theorem q7F_zneg_076_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-261, 160) (-13, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 8) (-259, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-259, 160) (-129, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-129, 80) (-257, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-257, 160) (-8, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-8, 5) (-51, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 32) (-127, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-127, 80) (-253, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-253, 160) (-63, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-63, 40) (-251, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-251, 160) (-25, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-25, 16) (-249, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_076_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-249, 160) (-31, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_076 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_076_b = true := by
  simp only [q7F_zneg_076_b, cellsOK, q7F_zneg_076_cell0, q7F_zneg_076_cell1, q7F_zneg_076_cell2, q7F_zneg_076_cell3, q7F_zneg_076_cell4, q7F_zneg_076_cell5, q7F_zneg_076_cell6, q7F_zneg_076_cell7, q7F_zneg_076_cell8, q7F_zneg_076_cell9, q7F_zneg_076_cell10, q7F_zneg_076_cell11, q7F_zneg_076_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1001..1013 of piece `zneg` (q = 7). -/
def q7F_zneg_077_b : List QF := [
  (-31, 20), (-247, 160), (-123, 80), (-49, 32),
  (-61, 40), (-243, 160), (-121, 80), (-241, 160),
  (-3, 2), (-239, 160), (-119, 80), (-237, 160),
  (-59, 40), (-47, 32)]

private theorem q7F_zneg_077_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 20) (-247, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-247, 160) (-123, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-123, 80) (-49, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 32) (-61, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-61, 40) (-243, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-243, 160) (-121, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-121, 80) (-241, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-241, 160) (-3, 2)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-3, 2) (-239, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-239, 160) (-119, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-119, 80) (-237, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-237, 160) (-59, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_077_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-59, 40) (-47, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_077 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_077_b = true := by
  simp only [q7F_zneg_077_b, cellsOK, q7F_zneg_077_cell0, q7F_zneg_077_cell1, q7F_zneg_077_cell2, q7F_zneg_077_cell3, q7F_zneg_077_cell4, q7F_zneg_077_cell5, q7F_zneg_077_cell6, q7F_zneg_077_cell7, q7F_zneg_077_cell8, q7F_zneg_077_cell9, q7F_zneg_077_cell10, q7F_zneg_077_cell11, q7F_zneg_077_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
