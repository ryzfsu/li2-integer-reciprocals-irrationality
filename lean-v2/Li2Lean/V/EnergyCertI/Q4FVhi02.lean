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

public import Li2Lean.V.EnergyCertI.Q4Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 140..149 of piece `vhi` (q = 4). -/
def q4F_vhi_014_b : List QF := [
  (227, 320), (909, 1280), (91, 128), (911, 1280),
  (57, 80), (913, 1280), (457, 640), (183, 256),
  (229, 320), (917, 1280), (459, 640)]

private theorem root088_m3_q4F_vhi_014_cell000 :
    qlt (227, 320) (909, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (227, 320) (909, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell001 :
    qlt (909, 1280) (91, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (909, 1280) (91, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell002 :
    qlt (91, 128) (911, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (91, 128) (911, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell003 :
    qlt (911, 1280) (57, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (911, 1280) (57, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell004 :
    qlt (57, 80) (913, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (57, 80) (913, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell005 :
    qlt (913, 1280) (457, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (913, 1280) (457, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell006 :
    qlt (457, 640) (183, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (457, 640) (183, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell007 :
    qlt (183, 256) (229, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (183, 256) (229, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell008 :
    qlt (229, 320) (917, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (229, 320) (917, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_014_cell009 :
    qlt (917, 1280) (459, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (917, 1280) (459, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_014 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_014_b = true := by
  simp only [q4F_vhi_014_b, cellsOK, root088_m3_q4F_vhi_014_cell000.1, root088_m3_q4F_vhi_014_cell000.2, root088_m3_q4F_vhi_014_cell001.1, root088_m3_q4F_vhi_014_cell001.2, root088_m3_q4F_vhi_014_cell002.1, root088_m3_q4F_vhi_014_cell002.2, root088_m3_q4F_vhi_014_cell003.1, root088_m3_q4F_vhi_014_cell003.2, root088_m3_q4F_vhi_014_cell004.1, root088_m3_q4F_vhi_014_cell004.2, root088_m3_q4F_vhi_014_cell005.1, root088_m3_q4F_vhi_014_cell005.2, root088_m3_q4F_vhi_014_cell006.1, root088_m3_q4F_vhi_014_cell006.2, root088_m3_q4F_vhi_014_cell007.1, root088_m3_q4F_vhi_014_cell007.2, root088_m3_q4F_vhi_014_cell008.1, root088_m3_q4F_vhi_014_cell008.2, root088_m3_q4F_vhi_014_cell009.1, root088_m3_q4F_vhi_014_cell009.2, Bool.true_and]

/-- Breakpoints of cells 150..159 of piece `vhi` (q = 4). -/
def q4F_vhi_015_b : List QF := [
  (459, 640), (919, 1280), (23, 32), (921, 1280),
  (461, 640), (923, 1280), (231, 320), (185, 256),
  (463, 640), (927, 1280), (29, 40)]

private theorem root088_m3_q4F_vhi_015_cell000 :
    qlt (459, 640) (919, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (459, 640) (919, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell001 :
    qlt (919, 1280) (23, 32) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (919, 1280) (23, 32)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell002 :
    qlt (23, 32) (921, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (23, 32) (921, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell003 :
    qlt (921, 1280) (461, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (921, 1280) (461, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell004 :
    qlt (461, 640) (923, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (461, 640) (923, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell005 :
    qlt (923, 1280) (231, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (923, 1280) (231, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell006 :
    qlt (231, 320) (185, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (231, 320) (185, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell007 :
    qlt (185, 256) (463, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (185, 256) (463, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell008 :
    qlt (463, 640) (927, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (463, 640) (927, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_015_cell009 :
    qlt (927, 1280) (29, 40) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (927, 1280) (29, 40)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_015 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_015_b = true := by
  simp only [q4F_vhi_015_b, cellsOK, root088_m3_q4F_vhi_015_cell000.1, root088_m3_q4F_vhi_015_cell000.2, root088_m3_q4F_vhi_015_cell001.1, root088_m3_q4F_vhi_015_cell001.2, root088_m3_q4F_vhi_015_cell002.1, root088_m3_q4F_vhi_015_cell002.2, root088_m3_q4F_vhi_015_cell003.1, root088_m3_q4F_vhi_015_cell003.2, root088_m3_q4F_vhi_015_cell004.1, root088_m3_q4F_vhi_015_cell004.2, root088_m3_q4F_vhi_015_cell005.1, root088_m3_q4F_vhi_015_cell005.2, root088_m3_q4F_vhi_015_cell006.1, root088_m3_q4F_vhi_015_cell006.2, root088_m3_q4F_vhi_015_cell007.1, root088_m3_q4F_vhi_015_cell007.2, root088_m3_q4F_vhi_015_cell008.1, root088_m3_q4F_vhi_015_cell008.2, root088_m3_q4F_vhi_015_cell009.1, root088_m3_q4F_vhi_015_cell009.2, Bool.true_and]

/-- Breakpoints of cells 160..169 of piece `vhi` (q = 4). -/
def q4F_vhi_016_b : List QF := [
  (29, 40), (929, 1280), (93, 128), (931, 1280),
  (233, 320), (933, 1280), (467, 640), (187, 256),
  (117, 160), (937, 1280), (469, 640)]

private theorem root088_m3_q4F_vhi_016_cell000 :
    qlt (29, 40) (929, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (29, 40) (929, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell001 :
    qlt (929, 1280) (93, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (929, 1280) (93, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell002 :
    qlt (93, 128) (931, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (93, 128) (931, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell003 :
    qlt (931, 1280) (233, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (931, 1280) (233, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell004 :
    qlt (233, 320) (933, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (233, 320) (933, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell005 :
    qlt (933, 1280) (467, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (933, 1280) (467, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell006 :
    qlt (467, 640) (187, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (467, 640) (187, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell007 :
    qlt (187, 256) (117, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (187, 256) (117, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell008 :
    qlt (117, 160) (937, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (117, 160) (937, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_016_cell009 :
    qlt (937, 1280) (469, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (937, 1280) (469, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_016 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_016_b = true := by
  simp only [q4F_vhi_016_b, cellsOK, root088_m3_q4F_vhi_016_cell000.1, root088_m3_q4F_vhi_016_cell000.2, root088_m3_q4F_vhi_016_cell001.1, root088_m3_q4F_vhi_016_cell001.2, root088_m3_q4F_vhi_016_cell002.1, root088_m3_q4F_vhi_016_cell002.2, root088_m3_q4F_vhi_016_cell003.1, root088_m3_q4F_vhi_016_cell003.2, root088_m3_q4F_vhi_016_cell004.1, root088_m3_q4F_vhi_016_cell004.2, root088_m3_q4F_vhi_016_cell005.1, root088_m3_q4F_vhi_016_cell005.2, root088_m3_q4F_vhi_016_cell006.1, root088_m3_q4F_vhi_016_cell006.2, root088_m3_q4F_vhi_016_cell007.1, root088_m3_q4F_vhi_016_cell007.2, root088_m3_q4F_vhi_016_cell008.1, root088_m3_q4F_vhi_016_cell008.2, root088_m3_q4F_vhi_016_cell009.1, root088_m3_q4F_vhi_016_cell009.2, Bool.true_and]

/-- Breakpoints of cells 170..179 of piece `vhi` (q = 4). -/
def q4F_vhi_017_b : List QF := [
  (469, 640), (939, 1280), (47, 64), (941, 1280),
  (471, 640), (943, 1280), (59, 80), (189, 256),
  (473, 640), (947, 1280), (237, 320)]

private theorem root088_m3_q4F_vhi_017_cell000 :
    qlt (469, 640) (939, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (469, 640) (939, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell001 :
    qlt (939, 1280) (47, 64) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (939, 1280) (47, 64)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell002 :
    qlt (47, 64) (941, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (47, 64) (941, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell003 :
    qlt (941, 1280) (471, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (941, 1280) (471, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell004 :
    qlt (471, 640) (943, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (471, 640) (943, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell005 :
    qlt (943, 1280) (59, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (943, 1280) (59, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell006 :
    qlt (59, 80) (189, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (59, 80) (189, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell007 :
    qlt (189, 256) (473, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (189, 256) (473, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell008 :
    qlt (473, 640) (947, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (473, 640) (947, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_017_cell009 :
    qlt (947, 1280) (237, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (947, 1280) (237, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_017 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_017_b = true := by
  simp only [q4F_vhi_017_b, cellsOK, root088_m3_q4F_vhi_017_cell000.1, root088_m3_q4F_vhi_017_cell000.2, root088_m3_q4F_vhi_017_cell001.1, root088_m3_q4F_vhi_017_cell001.2, root088_m3_q4F_vhi_017_cell002.1, root088_m3_q4F_vhi_017_cell002.2, root088_m3_q4F_vhi_017_cell003.1, root088_m3_q4F_vhi_017_cell003.2, root088_m3_q4F_vhi_017_cell004.1, root088_m3_q4F_vhi_017_cell004.2, root088_m3_q4F_vhi_017_cell005.1, root088_m3_q4F_vhi_017_cell005.2, root088_m3_q4F_vhi_017_cell006.1, root088_m3_q4F_vhi_017_cell006.2, root088_m3_q4F_vhi_017_cell007.1, root088_m3_q4F_vhi_017_cell007.2, root088_m3_q4F_vhi_017_cell008.1, root088_m3_q4F_vhi_017_cell008.2, root088_m3_q4F_vhi_017_cell009.1, root088_m3_q4F_vhi_017_cell009.2, Bool.true_and]

/-- Breakpoints of cells 180..189 of piece `vhi` (q = 4). -/
def q4F_vhi_018_b : List QF := [
  (237, 320), (949, 1280), (95, 128), (951, 1280),
  (119, 160), (953, 1280), (477, 640), (191, 256),
  (239, 320), (957, 1280), (479, 640)]

private theorem root088_m3_q4F_vhi_018_cell000 :
    qlt (237, 320) (949, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (237, 320) (949, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell001 :
    qlt (949, 1280) (95, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (949, 1280) (95, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell002 :
    qlt (95, 128) (951, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (95, 128) (951, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell003 :
    qlt (951, 1280) (119, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (951, 1280) (119, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell004 :
    qlt (119, 160) (953, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (119, 160) (953, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell005 :
    qlt (953, 1280) (477, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (953, 1280) (477, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell006 :
    qlt (477, 640) (191, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (477, 640) (191, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell007 :
    qlt (191, 256) (239, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (191, 256) (239, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell008 :
    qlt (239, 320) (957, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (239, 320) (957, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_018_cell009 :
    qlt (957, 1280) (479, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (957, 1280) (479, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_018 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_018_b = true := by
  simp only [q4F_vhi_018_b, cellsOK, root088_m3_q4F_vhi_018_cell000.1, root088_m3_q4F_vhi_018_cell000.2, root088_m3_q4F_vhi_018_cell001.1, root088_m3_q4F_vhi_018_cell001.2, root088_m3_q4F_vhi_018_cell002.1, root088_m3_q4F_vhi_018_cell002.2, root088_m3_q4F_vhi_018_cell003.1, root088_m3_q4F_vhi_018_cell003.2, root088_m3_q4F_vhi_018_cell004.1, root088_m3_q4F_vhi_018_cell004.2, root088_m3_q4F_vhi_018_cell005.1, root088_m3_q4F_vhi_018_cell005.2, root088_m3_q4F_vhi_018_cell006.1, root088_m3_q4F_vhi_018_cell006.2, root088_m3_q4F_vhi_018_cell007.1, root088_m3_q4F_vhi_018_cell007.2, root088_m3_q4F_vhi_018_cell008.1, root088_m3_q4F_vhi_018_cell008.2, root088_m3_q4F_vhi_018_cell009.1, root088_m3_q4F_vhi_018_cell009.2, Bool.true_and]

/-- Breakpoints of cells 190..199 of piece `vhi` (q = 4). -/
def q4F_vhi_019_b : List QF := [
  (479, 640), (959, 1280), (3, 4), (961, 1280),
  (481, 640), (963, 1280), (241, 320), (193, 256),
  (483, 640), (967, 1280), (121, 160)]

private theorem root088_m3_q4F_vhi_019_cell000 :
    qlt (479, 640) (959, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (479, 640) (959, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell001 :
    qlt (959, 1280) (3, 4) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (959, 1280) (3, 4)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell002 :
    qlt (3, 4) (961, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (3, 4) (961, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell003 :
    qlt (961, 1280) (481, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (961, 1280) (481, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell004 :
    qlt (481, 640) (963, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (481, 640) (963, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell005 :
    qlt (963, 1280) (241, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (963, 1280) (241, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell006 :
    qlt (241, 320) (193, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (241, 320) (193, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell007 :
    qlt (193, 256) (483, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (193, 256) (483, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell008 :
    qlt (483, 640) (967, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (483, 640) (967, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_019_cell009 :
    qlt (967, 1280) (121, 160) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (967, 1280) (121, 160)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_019 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_019_b = true := by
  simp only [q4F_vhi_019_b, cellsOK, root088_m3_q4F_vhi_019_cell000.1, root088_m3_q4F_vhi_019_cell000.2, root088_m3_q4F_vhi_019_cell001.1, root088_m3_q4F_vhi_019_cell001.2, root088_m3_q4F_vhi_019_cell002.1, root088_m3_q4F_vhi_019_cell002.2, root088_m3_q4F_vhi_019_cell003.1, root088_m3_q4F_vhi_019_cell003.2, root088_m3_q4F_vhi_019_cell004.1, root088_m3_q4F_vhi_019_cell004.2, root088_m3_q4F_vhi_019_cell005.1, root088_m3_q4F_vhi_019_cell005.2, root088_m3_q4F_vhi_019_cell006.1, root088_m3_q4F_vhi_019_cell006.2, root088_m3_q4F_vhi_019_cell007.1, root088_m3_q4F_vhi_019_cell007.2, root088_m3_q4F_vhi_019_cell008.1, root088_m3_q4F_vhi_019_cell008.2, root088_m3_q4F_vhi_019_cell009.1, root088_m3_q4F_vhi_019_cell009.2, Bool.true_and]

/-- Breakpoints of cells 200..209 of piece `vhi` (q = 4). -/
def q4F_vhi_020_b : List QF := [
  (121, 160), (969, 1280), (97, 128), (971, 1280),
  (243, 320), (973, 1280), (487, 640), (195, 256),
  (61, 80), (977, 1280), (489, 640)]

private theorem root088_m3_q4F_vhi_020_cell000 :
    qlt (121, 160) (969, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (121, 160) (969, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell001 :
    qlt (969, 1280) (97, 128) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (969, 1280) (97, 128)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell002 :
    qlt (97, 128) (971, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (97, 128) (971, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell003 :
    qlt (971, 1280) (243, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (971, 1280) (243, 320)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell004 :
    qlt (243, 320) (973, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (243, 320) (973, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell005 :
    qlt (973, 1280) (487, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (973, 1280) (487, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell006 :
    qlt (487, 640) (195, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (487, 640) (195, 256)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell007 :
    qlt (195, 256) (61, 80) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (195, 256) (61, 80)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell008 :
    qlt (61, 80) (977, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (61, 80) (977, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vhi_020_cell009 :
    qlt (977, 1280) (489, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vhi) (977, 1280) (489, 640)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vhi_020 :
    cellsOK (fieldUB q4D 4 vLogRF .vhi) (kvQ 4) q4F_vhi_020_b = true := by
  simp only [q4F_vhi_020_b, cellsOK, root088_m3_q4F_vhi_020_cell000.1, root088_m3_q4F_vhi_020_cell000.2, root088_m3_q4F_vhi_020_cell001.1, root088_m3_q4F_vhi_020_cell001.2, root088_m3_q4F_vhi_020_cell002.1, root088_m3_q4F_vhi_020_cell002.2, root088_m3_q4F_vhi_020_cell003.1, root088_m3_q4F_vhi_020_cell003.2, root088_m3_q4F_vhi_020_cell004.1, root088_m3_q4F_vhi_020_cell004.2, root088_m3_q4F_vhi_020_cell005.1, root088_m3_q4F_vhi_020_cell005.2, root088_m3_q4F_vhi_020_cell006.1, root088_m3_q4F_vhi_020_cell006.2, root088_m3_q4F_vhi_020_cell007.1, root088_m3_q4F_vhi_020_cell007.2, root088_m3_q4F_vhi_020_cell008.1, root088_m3_q4F_vhi_020_cell008.2, root088_m3_q4F_vhi_020_cell009.1, root088_m3_q4F_vhi_020_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
