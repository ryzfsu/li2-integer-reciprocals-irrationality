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

/-- Breakpoints of cells 936..948 of piece `zneg` (q = 5). -/
def q5F_zneg_072_b : List QF := [
  (-3593, 2560), (-1791, 1280), (-3571, 2560), (-89, 64),
  (-3549, 2560), (-1769, 1280), (-3527, 2560), (-879, 640),
  (-701, 512), (-1747, 1280), (-3483, 2560), (-217, 160),
  (-3461, 2560), (-345, 256)]

private theorem q5F_zneg_072_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3593, 2560) (-1791, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1791, 1280) (-3571, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3571, 2560) (-89, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-89, 64) (-3549, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3549, 2560) (-1769, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1769, 1280) (-3527, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3527, 2560) (-879, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-879, 640) (-701, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-701, 512) (-1747, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1747, 1280) (-3483, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3483, 2560) (-217, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-217, 160) (-3461, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_072_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3461, 2560) (-345, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_072 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_072_b = true := by
  simp only [q5F_zneg_072_b, cellsOK, q5F_zneg_072_cell0, q5F_zneg_072_cell1, q5F_zneg_072_cell2, q5F_zneg_072_cell3, q5F_zneg_072_cell4, q5F_zneg_072_cell5, q5F_zneg_072_cell6, q5F_zneg_072_cell7, q5F_zneg_072_cell8, q5F_zneg_072_cell9, q5F_zneg_072_cell10, q5F_zneg_072_cell11, q5F_zneg_072_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 949..961 of piece `zneg` (q = 5). -/
def q5F_zneg_073_b : List QF := [
  (-345, 256), (-3439, 2560), (-857, 640), (-3417, 2560),
  (-1703, 1280), (-679, 512), (-423, 320), (-3373, 2560),
  (-1681, 1280), (-3351, 2560), (-167, 128), (-3329, 2560),
  (-1659, 1280), (-3307, 2560)]

private theorem q5F_zneg_073_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-345, 256) (-3439, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3439, 2560) (-857, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-857, 640) (-3417, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3417, 2560) (-1703, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1703, 1280) (-679, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-679, 512) (-423, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-423, 320) (-3373, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3373, 2560) (-1681, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1681, 1280) (-3351, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3351, 2560) (-167, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-167, 128) (-3329, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3329, 2560) (-1659, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_073_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1659, 1280) (-3307, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_073 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_073_b = true := by
  simp only [q5F_zneg_073_b, cellsOK, q5F_zneg_073_cell0, q5F_zneg_073_cell1, q5F_zneg_073_cell2, q5F_zneg_073_cell3, q5F_zneg_073_cell4, q5F_zneg_073_cell5, q5F_zneg_073_cell6, q5F_zneg_073_cell7, q5F_zneg_073_cell8, q5F_zneg_073_cell9, q5F_zneg_073_cell10, q5F_zneg_073_cell11, q5F_zneg_073_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 962..974 of piece `zneg` (q = 5). -/
def q5F_zneg_074_b : List QF := [
  (-3307, 2560), (-103, 80), (-657, 512), (-1637, 1280),
  (-3263, 2560), (-813, 640), (-3241, 2560), (-323, 256),
  (-3219, 2560), (-401, 320), (-3197, 2560), (-1593, 1280),
  (-635, 512), (-791, 640)]

private theorem q5F_zneg_074_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3307, 2560) (-103, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-103, 80) (-657, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-657, 512) (-1637, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1637, 1280) (-3263, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3263, 2560) (-813, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-813, 640) (-3241, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3241, 2560) (-323, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-323, 256) (-3219, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3219, 2560) (-401, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-401, 320) (-3197, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3197, 2560) (-1593, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1593, 1280) (-635, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_074_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-635, 512) (-791, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_074 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_074_b = true := by
  simp only [q5F_zneg_074_b, cellsOK, q5F_zneg_074_cell0, q5F_zneg_074_cell1, q5F_zneg_074_cell2, q5F_zneg_074_cell3, q5F_zneg_074_cell4, q5F_zneg_074_cell5, q5F_zneg_074_cell6, q5F_zneg_074_cell7, q5F_zneg_074_cell8, q5F_zneg_074_cell9, q5F_zneg_074_cell10, q5F_zneg_074_cell11, q5F_zneg_074_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 975..987 of piece `zneg` (q = 5). -/
def q5F_zneg_075_b : List QF := [
  (-791, 640), (-3153, 2560), (-1571, 1280), (-3131, 2560),
  (-39, 32), (-3109, 2560), (-1549, 1280), (-3087, 2560),
  (-769, 640), (-613, 512), (-1527, 1280), (-3043, 2560),
  (-379, 320), (-3021, 2560)]

private theorem q5F_zneg_075_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-791, 640) (-3153, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3153, 2560) (-1571, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1571, 1280) (-3131, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3131, 2560) (-39, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-39, 32) (-3109, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3109, 2560) (-1549, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1549, 1280) (-3087, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3087, 2560) (-769, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-769, 640) (-613, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-613, 512) (-1527, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1527, 1280) (-3043, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3043, 2560) (-379, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_075_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-379, 320) (-3021, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_075 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_075_b = true := by
  simp only [q5F_zneg_075_b, cellsOK, q5F_zneg_075_cell0, q5F_zneg_075_cell1, q5F_zneg_075_cell2, q5F_zneg_075_cell3, q5F_zneg_075_cell4, q5F_zneg_075_cell5, q5F_zneg_075_cell6, q5F_zneg_075_cell7, q5F_zneg_075_cell8, q5F_zneg_075_cell9, q5F_zneg_075_cell10, q5F_zneg_075_cell11, q5F_zneg_075_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 988..1000 of piece `zneg` (q = 5). -/
def q5F_zneg_076_b : List QF := [
  (-3021, 2560), (-301, 256), (-2999, 2560), (-747, 640),
  (-2977, 2560), (-1483, 1280), (-591, 512), (-23, 20),
  (-2933, 2560), (-1461, 1280), (-2911, 2560), (-145, 128),
  (-2889, 2560), (-1439, 1280)]

private theorem q5F_zneg_076_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3021, 2560) (-301, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-301, 256) (-2999, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2999, 2560) (-747, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-747, 640) (-2977, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2977, 2560) (-1483, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1483, 1280) (-591, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-591, 512) (-23, 20)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-23, 20) (-2933, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2933, 2560) (-1461, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1461, 1280) (-2911, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2911, 2560) (-145, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-145, 128) (-2889, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_076_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2889, 2560) (-1439, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_076 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_076_b = true := by
  simp only [q5F_zneg_076_b, cellsOK, q5F_zneg_076_cell0, q5F_zneg_076_cell1, q5F_zneg_076_cell2, q5F_zneg_076_cell3, q5F_zneg_076_cell4, q5F_zneg_076_cell5, q5F_zneg_076_cell6, q5F_zneg_076_cell7, q5F_zneg_076_cell8, q5F_zneg_076_cell9, q5F_zneg_076_cell10, q5F_zneg_076_cell11, q5F_zneg_076_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1001..1013 of piece `zneg` (q = 5). -/
def q5F_zneg_077_b : List QF := [
  (-1439, 1280), (-2867, 2560), (-357, 320), (-569, 512),
  (-1417, 1280), (-2823, 2560), (-703, 640), (-2801, 2560),
  (-279, 256), (-2779, 2560), (-173, 160), (-2757, 2560),
  (-1373, 1280), (-547, 512)]

private theorem q5F_zneg_077_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1439, 1280) (-2867, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2867, 2560) (-357, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-357, 320) (-569, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-569, 512) (-1417, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1417, 1280) (-2823, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2823, 2560) (-703, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-703, 640) (-2801, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2801, 2560) (-279, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-279, 256) (-2779, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2779, 2560) (-173, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-173, 160) (-2757, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2757, 2560) (-1373, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_077_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1373, 1280) (-547, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_077 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_077_b = true := by
  simp only [q5F_zneg_077_b, cellsOK, q5F_zneg_077_cell0, q5F_zneg_077_cell1, q5F_zneg_077_cell2, q5F_zneg_077_cell3, q5F_zneg_077_cell4, q5F_zneg_077_cell5, q5F_zneg_077_cell6, q5F_zneg_077_cell7, q5F_zneg_077_cell8, q5F_zneg_077_cell9, q5F_zneg_077_cell10, q5F_zneg_077_cell11, q5F_zneg_077_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
