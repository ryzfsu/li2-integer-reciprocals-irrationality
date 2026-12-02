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

/-- Breakpoints of cells 156..168 of piece `zneg` (q = 5). -/
def q5F_zneg_012_b : List QF := [
  (-12129, 2560), (-24247, 5120), (-6059, 1280), (-4845, 1024),
  (-12107, 2560), (-189, 40), (-2417, 512), (-6037, 1280),
  (-12063, 2560), (-3013, 640), (-12041, 2560), (-1203, 256),
  (-24049, 5120), (-12019, 2560)]

private theorem q5F_zneg_012_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12129, 2560) (-24247, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-24247, 5120) (-6059, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-6059, 1280) (-4845, 1024)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-4845, 1024) (-12107, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12107, 2560) (-189, 40)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-189, 40) (-2417, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2417, 512) (-6037, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-6037, 1280) (-12063, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12063, 2560) (-3013, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-3013, 640) (-12041, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12041, 2560) (-1203, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1203, 256) (-24049, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_012_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-24049, 5120) (-12019, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_012 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_012_b = true := by
  simp only [q5F_zneg_012_b, cellsOK, q5F_zneg_012_cell0, q5F_zneg_012_cell1, q5F_zneg_012_cell2, q5F_zneg_012_cell3, q5F_zneg_012_cell4, q5F_zneg_012_cell5, q5F_zneg_012_cell6, q5F_zneg_012_cell7, q5F_zneg_012_cell8, q5F_zneg_012_cell9, q5F_zneg_012_cell10, q5F_zneg_012_cell11, q5F_zneg_012_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 169..181 of piece `zneg` (q = 5). -/
def q5F_zneg_013_b : List QF := [
  (-12019, 2560), (-24027, 5120), (-1501, 320), (-11997, 2560),
  (-5993, 1280), (-2395, 512), (-2991, 640), (-11953, 2560),
  (-5971, 1280), (-11931, 2560), (-149, 32), (-11909, 2560),
  (-5949, 1280), (-11887, 2560)]

private theorem q5F_zneg_013_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-12019, 2560) (-24027, 5120)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-24027, 5120) (-1501, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1501, 320) (-11997, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11997, 2560) (-5993, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5993, 1280) (-2395, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2395, 512) (-2991, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2991, 640) (-11953, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11953, 2560) (-5971, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5971, 1280) (-11931, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11931, 2560) (-149, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-149, 32) (-11909, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11909, 2560) (-5949, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_013_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5949, 1280) (-11887, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_013 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_013_b = true := by
  simp only [q5F_zneg_013_b, cellsOK, q5F_zneg_013_cell0, q5F_zneg_013_cell1, q5F_zneg_013_cell2, q5F_zneg_013_cell3, q5F_zneg_013_cell4, q5F_zneg_013_cell5, q5F_zneg_013_cell6, q5F_zneg_013_cell7, q5F_zneg_013_cell8, q5F_zneg_013_cell9, q5F_zneg_013_cell10, q5F_zneg_013_cell11, q5F_zneg_013_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 182..194 of piece `zneg` (q = 5). -/
def q5F_zneg_014_b : List QF := [
  (-11887, 2560), (-2969, 640), (-2373, 512), (-5927, 1280),
  (-11843, 2560), (-1479, 320), (-11821, 2560), (-1181, 256),
  (-11799, 2560), (-2947, 640), (-11777, 2560), (-5883, 1280),
  (-2351, 512), (-367, 80)]

private theorem q5F_zneg_014_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11887, 2560) (-2969, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2969, 640) (-2373, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2373, 512) (-5927, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5927, 1280) (-11843, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11843, 2560) (-1479, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1479, 320) (-11821, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11821, 2560) (-1181, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1181, 256) (-11799, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11799, 2560) (-2947, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2947, 640) (-11777, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11777, 2560) (-5883, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5883, 1280) (-2351, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_014_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2351, 512) (-367, 80)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_014 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_014_b = true := by
  simp only [q5F_zneg_014_b, cellsOK, q5F_zneg_014_cell0, q5F_zneg_014_cell1, q5F_zneg_014_cell2, q5F_zneg_014_cell3, q5F_zneg_014_cell4, q5F_zneg_014_cell5, q5F_zneg_014_cell6, q5F_zneg_014_cell7, q5F_zneg_014_cell8, q5F_zneg_014_cell9, q5F_zneg_014_cell10, q5F_zneg_014_cell11, q5F_zneg_014_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 195..207 of piece `zneg` (q = 5). -/
def q5F_zneg_015_b : List QF := [
  (-367, 80), (-11733, 2560), (-5861, 1280), (-11711, 2560),
  (-585, 128), (-11689, 2560), (-5839, 1280), (-11667, 2560),
  (-1457, 320), (-2329, 512), (-5817, 1280), (-11623, 2560),
  (-2903, 640), (-11601, 2560)]

private theorem q5F_zneg_015_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-367, 80) (-11733, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11733, 2560) (-5861, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5861, 1280) (-11711, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11711, 2560) (-585, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-585, 128) (-11689, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11689, 2560) (-5839, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5839, 1280) (-11667, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11667, 2560) (-1457, 320)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1457, 320) (-2329, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2329, 512) (-5817, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5817, 1280) (-11623, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11623, 2560) (-2903, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_015_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2903, 640) (-11601, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_015 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_015_b = true := by
  simp only [q5F_zneg_015_b, cellsOK, q5F_zneg_015_cell0, q5F_zneg_015_cell1, q5F_zneg_015_cell2, q5F_zneg_015_cell3, q5F_zneg_015_cell4, q5F_zneg_015_cell5, q5F_zneg_015_cell6, q5F_zneg_015_cell7, q5F_zneg_015_cell8, q5F_zneg_015_cell9, q5F_zneg_015_cell10, q5F_zneg_015_cell11, q5F_zneg_015_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 208..220 of piece `zneg` (q = 5). -/
def q5F_zneg_016_b : List QF := [
  (-11601, 2560), (-1159, 256), (-11579, 2560), (-723, 160),
  (-11557, 2560), (-5773, 1280), (-2307, 512), (-2881, 640),
  (-11513, 2560), (-5751, 1280), (-11491, 2560), (-287, 64),
  (-11469, 2560), (-5729, 1280)]

private theorem q5F_zneg_016_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11601, 2560) (-1159, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1159, 256) (-11579, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11579, 2560) (-723, 160)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-723, 160) (-11557, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11557, 2560) (-5773, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5773, 1280) (-2307, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2307, 512) (-2881, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2881, 640) (-11513, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11513, 2560) (-5751, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5751, 1280) (-11491, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11491, 2560) (-287, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-287, 64) (-11469, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_016_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11469, 2560) (-5729, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_016 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_016_b = true := by
  simp only [q5F_zneg_016_b, cellsOK, q5F_zneg_016_cell0, q5F_zneg_016_cell1, q5F_zneg_016_cell2, q5F_zneg_016_cell3, q5F_zneg_016_cell4, q5F_zneg_016_cell5, q5F_zneg_016_cell6, q5F_zneg_016_cell7, q5F_zneg_016_cell8, q5F_zneg_016_cell9, q5F_zneg_016_cell10, q5F_zneg_016_cell11, q5F_zneg_016_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 221..233 of piece `zneg` (q = 5). -/
def q5F_zneg_017_b : List QF := [
  (-5729, 1280), (-11447, 2560), (-2859, 640), (-2285, 512),
  (-5707, 1280), (-11403, 2560), (-89, 20), (-11381, 2560),
  (-1137, 256), (-11359, 2560), (-2837, 640), (-11337, 2560),
  (-5663, 1280), (-2263, 512)]

private theorem q5F_zneg_017_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5729, 1280) (-11447, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11447, 2560) (-2859, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2859, 640) (-2285, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2285, 512) (-5707, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5707, 1280) (-11403, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell5 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11403, 2560) (-89, 20)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell6 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-89, 20) (-11381, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell7 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11381, 2560) (-1137, 256)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell8 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-1137, 256) (-11359, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell9 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11359, 2560) (-2837, 640)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell10 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-2837, 640) (-11337, 2560)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell11 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-11337, 2560) (-5663, 1280)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_zneg_017_cell12 :
    hiLt (fieldUB q5D 5 vLogRF .zneg (-5663, 1280) (-2263, 512)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2392 transcendental evaluations (field mode). -/
theorem q5F_zneg_017 :
    cellsOK (fieldUB q5D 5 vLogRF .zneg) (kzQ 5) q5F_zneg_017_b = true := by
  simp only [q5F_zneg_017_b, cellsOK, q5F_zneg_017_cell0, q5F_zneg_017_cell1, q5F_zneg_017_cell2, q5F_zneg_017_cell3, q5F_zneg_017_cell4, q5F_zneg_017_cell5, q5F_zneg_017_cell6, q5F_zneg_017_cell7, q5F_zneg_017_cell8, q5F_zneg_017_cell9, q5F_zneg_017_cell10, q5F_zneg_017_cell11, q5F_zneg_017_cell12]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
