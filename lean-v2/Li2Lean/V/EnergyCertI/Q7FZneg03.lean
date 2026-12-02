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

/-- Breakpoints of cells 234..246 of piece `zneg` (q = 7). -/
def q7F_zneg_018_b : List QF := [
  (-203, 32), (-507, 80), (-1013, 160), (-253, 40),
  (-1011, 160), (-101, 16), (-1009, 160), (-63, 10),
  (-1007, 160), (-503, 80), (-201, 32), (-251, 40),
  (-1003, 160), (-501, 80)]

private theorem q7F_zneg_018_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-203, 32) (-507, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-507, 80) (-1013, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1013, 160) (-253, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-253, 40) (-1011, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1011, 160) (-101, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-101, 16) (-1009, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1009, 160) (-63, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-63, 10) (-1007, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1007, 160) (-503, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-503, 80) (-201, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-201, 32) (-251, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-251, 40) (-1003, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_018_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1003, 160) (-501, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_018 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_018_b = true := by
  simp only [q7F_zneg_018_b, cellsOK, q7F_zneg_018_cell0, q7F_zneg_018_cell1, q7F_zneg_018_cell2, q7F_zneg_018_cell3, q7F_zneg_018_cell4, q7F_zneg_018_cell5, q7F_zneg_018_cell6, q7F_zneg_018_cell7, q7F_zneg_018_cell8, q7F_zneg_018_cell9, q7F_zneg_018_cell10, q7F_zneg_018_cell11, q7F_zneg_018_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 247..259 of piece `zneg` (q = 7). -/
def q7F_zneg_019_b : List QF := [
  (-501, 80), (-1001, 160), (-25, 4), (-999, 160),
  (-499, 80), (-997, 160), (-249, 40), (-199, 32),
  (-497, 80), (-993, 160), (-31, 5), (-991, 160),
  (-99, 16), (-989, 160)]

private theorem q7F_zneg_019_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-501, 80) (-1001, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-1001, 160) (-25, 4)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-25, 4) (-999, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-999, 160) (-499, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-499, 80) (-997, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-997, 160) (-249, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-249, 40) (-199, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-199, 32) (-497, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-497, 80) (-993, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-993, 160) (-31, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-31, 5) (-991, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-991, 160) (-99, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_019_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-99, 16) (-989, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_019 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_019_b = true := by
  simp only [q7F_zneg_019_b, cellsOK, q7F_zneg_019_cell0, q7F_zneg_019_cell1, q7F_zneg_019_cell2, q7F_zneg_019_cell3, q7F_zneg_019_cell4, q7F_zneg_019_cell5, q7F_zneg_019_cell6, q7F_zneg_019_cell7, q7F_zneg_019_cell8, q7F_zneg_019_cell9, q7F_zneg_019_cell10, q7F_zneg_019_cell11, q7F_zneg_019_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 260..272 of piece `zneg` (q = 7). -/
def q7F_zneg_020_b : List QF := [
  (-989, 160), (-247, 40), (-987, 160), (-493, 80),
  (-197, 32), (-123, 20), (-983, 160), (-491, 80),
  (-981, 160), (-49, 8), (-979, 160), (-489, 80),
  (-977, 160), (-61, 10)]

private theorem q7F_zneg_020_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-989, 160) (-247, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-247, 40) (-987, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-987, 160) (-493, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-493, 80) (-197, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-197, 32) (-123, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-123, 20) (-983, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-983, 160) (-491, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-491, 80) (-981, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-981, 160) (-49, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 8) (-979, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-979, 160) (-489, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-489, 80) (-977, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_020_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-977, 160) (-61, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_020 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_020_b = true := by
  simp only [q7F_zneg_020_b, cellsOK, q7F_zneg_020_cell0, q7F_zneg_020_cell1, q7F_zneg_020_cell2, q7F_zneg_020_cell3, q7F_zneg_020_cell4, q7F_zneg_020_cell5, q7F_zneg_020_cell6, q7F_zneg_020_cell7, q7F_zneg_020_cell8, q7F_zneg_020_cell9, q7F_zneg_020_cell10, q7F_zneg_020_cell11, q7F_zneg_020_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 273..285 of piece `zneg` (q = 7). -/
def q7F_zneg_021_b : List QF := [
  (-61, 10), (-195, 32), (-487, 80), (-973, 160),
  (-243, 40), (-971, 160), (-97, 16), (-969, 160),
  (-121, 20), (-967, 160), (-483, 80), (-193, 32),
  (-241, 40), (-963, 160)]

private theorem q7F_zneg_021_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-61, 10) (-195, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-195, 32) (-487, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-487, 80) (-973, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-973, 160) (-243, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-243, 40) (-971, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-971, 160) (-97, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-97, 16) (-969, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-969, 160) (-121, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-121, 20) (-967, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-967, 160) (-483, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-483, 80) (-193, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-193, 32) (-241, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_021_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-241, 40) (-963, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_021 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_021_b = true := by
  simp only [q7F_zneg_021_b, cellsOK, q7F_zneg_021_cell0, q7F_zneg_021_cell1, q7F_zneg_021_cell2, q7F_zneg_021_cell3, q7F_zneg_021_cell4, q7F_zneg_021_cell5, q7F_zneg_021_cell6, q7F_zneg_021_cell7, q7F_zneg_021_cell8, q7F_zneg_021_cell9, q7F_zneg_021_cell10, q7F_zneg_021_cell11, q7F_zneg_021_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 286..298 of piece `zneg` (q = 7). -/
def q7F_zneg_022_b : List QF := [
  (-963, 160), (-481, 80), (-961, 160), (-6, 1),
  (-959, 160), (-479, 80), (-957, 160), (-239, 40),
  (-191, 32), (-477, 80), (-953, 160), (-119, 20),
  (-951, 160), (-95, 16)]

private theorem q7F_zneg_022_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-963, 160) (-481, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-481, 80) (-961, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-961, 160) (-6, 1)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-6, 1) (-959, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-959, 160) (-479, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-479, 80) (-957, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-957, 160) (-239, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-239, 40) (-191, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-191, 32) (-477, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-477, 80) (-953, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-953, 160) (-119, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-119, 20) (-951, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_022_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-951, 160) (-95, 16)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_022 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_022_b = true := by
  simp only [q7F_zneg_022_b, cellsOK, q7F_zneg_022_cell0, q7F_zneg_022_cell1, q7F_zneg_022_cell2, q7F_zneg_022_cell3, q7F_zneg_022_cell4, q7F_zneg_022_cell5, q7F_zneg_022_cell6, q7F_zneg_022_cell7, q7F_zneg_022_cell8, q7F_zneg_022_cell9, q7F_zneg_022_cell10, q7F_zneg_022_cell11, q7F_zneg_022_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 299..311 of piece `zneg` (q = 7). -/
def q7F_zneg_023_b : List QF := [
  (-95, 16), (-949, 160), (-237, 40), (-947, 160),
  (-473, 80), (-189, 32), (-59, 10), (-943, 160),
  (-471, 80), (-941, 160), (-47, 8), (-939, 160),
  (-469, 80), (-937, 160)]

private theorem q7F_zneg_023_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-95, 16) (-949, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-949, 160) (-237, 40)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-237, 40) (-947, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-947, 160) (-473, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-473, 80) (-189, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-189, 32) (-59, 10)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-59, 10) (-943, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-943, 160) (-471, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-471, 80) (-941, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-941, 160) (-47, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-47, 8) (-939, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-939, 160) (-469, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_023_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-469, 80) (-937, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_023 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_023_b = true := by
  simp only [q7F_zneg_023_b, cellsOK, q7F_zneg_023_cell0, q7F_zneg_023_cell1, q7F_zneg_023_cell2, q7F_zneg_023_cell3, q7F_zneg_023_cell4, q7F_zneg_023_cell5, q7F_zneg_023_cell6, q7F_zneg_023_cell7, q7F_zneg_023_cell8, q7F_zneg_023_cell9, q7F_zneg_023_cell10, q7F_zneg_023_cell11, q7F_zneg_023_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
