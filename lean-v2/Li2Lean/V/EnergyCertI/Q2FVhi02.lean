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

public import Li2Lean.V.EnergyCertI.Q2Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 120..129 of piece `vhi` (q = 2). -/
def q2F_vhi_012_b : List QF := [
  (111, 160), (889, 1280), (89, 128), (891, 1280),
  (223, 320), (893, 1280), (447, 640), (179, 256),
  (7, 10), (897, 1280), (449, 640)]

private theorem root088_m3_q2F_vhi_012_cell000 :
    qlt (111, 160) (889, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (111, 160) (889, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell001 :
    qlt (889, 1280) (89, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (889, 1280) (89, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell002 :
    qlt (89, 128) (891, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (89, 128) (891, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell003 :
    qlt (891, 1280) (223, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (891, 1280) (223, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell004 :
    qlt (223, 320) (893, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (223, 320) (893, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell005 :
    qlt (893, 1280) (447, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (893, 1280) (447, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell006 :
    qlt (447, 640) (179, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (447, 640) (179, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell007 :
    qlt (179, 256) (7, 10) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (179, 256) (7, 10)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell008 :
    qlt (7, 10) (897, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (7, 10) (897, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_012_cell009 :
    qlt (897, 1280) (449, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (897, 1280) (449, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_012 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_012_b = true := by
  simp only [q2F_vhi_012_b, cellsOK, root088_m3_q2F_vhi_012_cell000.1, root088_m3_q2F_vhi_012_cell000.2, root088_m3_q2F_vhi_012_cell001.1, root088_m3_q2F_vhi_012_cell001.2, root088_m3_q2F_vhi_012_cell002.1, root088_m3_q2F_vhi_012_cell002.2, root088_m3_q2F_vhi_012_cell003.1, root088_m3_q2F_vhi_012_cell003.2, root088_m3_q2F_vhi_012_cell004.1, root088_m3_q2F_vhi_012_cell004.2, root088_m3_q2F_vhi_012_cell005.1, root088_m3_q2F_vhi_012_cell005.2, root088_m3_q2F_vhi_012_cell006.1, root088_m3_q2F_vhi_012_cell006.2, root088_m3_q2F_vhi_012_cell007.1, root088_m3_q2F_vhi_012_cell007.2, root088_m3_q2F_vhi_012_cell008.1, root088_m3_q2F_vhi_012_cell008.2, root088_m3_q2F_vhi_012_cell009.1, root088_m3_q2F_vhi_012_cell009.2, Bool.true_and]

/-- Breakpoints of cells 130..139 of piece `vhi` (q = 2). -/
def q2F_vhi_013_b : List QF := [
  (449, 640), (899, 1280), (45, 64), (901, 1280),
  (451, 640), (903, 1280), (113, 160), (181, 256),
  (453, 640), (907, 1280), (227, 320)]

private theorem root088_m3_q2F_vhi_013_cell000 :
    qlt (449, 640) (899, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (449, 640) (899, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell001 :
    qlt (899, 1280) (45, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (899, 1280) (45, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell002 :
    qlt (45, 64) (901, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (45, 64) (901, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell003 :
    qlt (901, 1280) (451, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (901, 1280) (451, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell004 :
    qlt (451, 640) (903, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (451, 640) (903, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell005 :
    qlt (903, 1280) (113, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (903, 1280) (113, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell006 :
    qlt (113, 160) (181, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (113, 160) (181, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell007 :
    qlt (181, 256) (453, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (181, 256) (453, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell008 :
    qlt (453, 640) (907, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (453, 640) (907, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_013_cell009 :
    qlt (907, 1280) (227, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (907, 1280) (227, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_013 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_013_b = true := by
  simp only [q2F_vhi_013_b, cellsOK, root088_m3_q2F_vhi_013_cell000.1, root088_m3_q2F_vhi_013_cell000.2, root088_m3_q2F_vhi_013_cell001.1, root088_m3_q2F_vhi_013_cell001.2, root088_m3_q2F_vhi_013_cell002.1, root088_m3_q2F_vhi_013_cell002.2, root088_m3_q2F_vhi_013_cell003.1, root088_m3_q2F_vhi_013_cell003.2, root088_m3_q2F_vhi_013_cell004.1, root088_m3_q2F_vhi_013_cell004.2, root088_m3_q2F_vhi_013_cell005.1, root088_m3_q2F_vhi_013_cell005.2, root088_m3_q2F_vhi_013_cell006.1, root088_m3_q2F_vhi_013_cell006.2, root088_m3_q2F_vhi_013_cell007.1, root088_m3_q2F_vhi_013_cell007.2, root088_m3_q2F_vhi_013_cell008.1, root088_m3_q2F_vhi_013_cell008.2, root088_m3_q2F_vhi_013_cell009.1, root088_m3_q2F_vhi_013_cell009.2, Bool.true_and]

/-- Breakpoints of cells 140..149 of piece `vhi` (q = 2). -/
def q2F_vhi_014_b : List QF := [
  (227, 320), (909, 1280), (91, 128), (911, 1280),
  (57, 80), (913, 1280), (457, 640), (183, 256),
  (229, 320), (917, 1280), (459, 640)]

private theorem root088_m3_q2F_vhi_014_cell000 :
    qlt (227, 320) (909, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (227, 320) (909, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell001 :
    qlt (909, 1280) (91, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (909, 1280) (91, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell002 :
    qlt (91, 128) (911, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (91, 128) (911, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell003 :
    qlt (911, 1280) (57, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (911, 1280) (57, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell004 :
    qlt (57, 80) (913, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (57, 80) (913, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell005 :
    qlt (913, 1280) (457, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (913, 1280) (457, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell006 :
    qlt (457, 640) (183, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (457, 640) (183, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell007 :
    qlt (183, 256) (229, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (183, 256) (229, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell008 :
    qlt (229, 320) (917, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (229, 320) (917, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_014_cell009 :
    qlt (917, 1280) (459, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (917, 1280) (459, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_014 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_014_b = true := by
  simp only [q2F_vhi_014_b, cellsOK, root088_m3_q2F_vhi_014_cell000.1, root088_m3_q2F_vhi_014_cell000.2, root088_m3_q2F_vhi_014_cell001.1, root088_m3_q2F_vhi_014_cell001.2, root088_m3_q2F_vhi_014_cell002.1, root088_m3_q2F_vhi_014_cell002.2, root088_m3_q2F_vhi_014_cell003.1, root088_m3_q2F_vhi_014_cell003.2, root088_m3_q2F_vhi_014_cell004.1, root088_m3_q2F_vhi_014_cell004.2, root088_m3_q2F_vhi_014_cell005.1, root088_m3_q2F_vhi_014_cell005.2, root088_m3_q2F_vhi_014_cell006.1, root088_m3_q2F_vhi_014_cell006.2, root088_m3_q2F_vhi_014_cell007.1, root088_m3_q2F_vhi_014_cell007.2, root088_m3_q2F_vhi_014_cell008.1, root088_m3_q2F_vhi_014_cell008.2, root088_m3_q2F_vhi_014_cell009.1, root088_m3_q2F_vhi_014_cell009.2, Bool.true_and]

/-- Breakpoints of cells 150..159 of piece `vhi` (q = 2). -/
def q2F_vhi_015_b : List QF := [
  (459, 640), (919, 1280), (23, 32), (921, 1280),
  (461, 640), (923, 1280), (231, 320), (185, 256),
  (463, 640), (927, 1280), (29, 40)]

private theorem root088_m3_q2F_vhi_015_cell000 :
    qlt (459, 640) (919, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (459, 640) (919, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell001 :
    qlt (919, 1280) (23, 32) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (919, 1280) (23, 32)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell002 :
    qlt (23, 32) (921, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (23, 32) (921, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell003 :
    qlt (921, 1280) (461, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (921, 1280) (461, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell004 :
    qlt (461, 640) (923, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (461, 640) (923, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell005 :
    qlt (923, 1280) (231, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (923, 1280) (231, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell006 :
    qlt (231, 320) (185, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (231, 320) (185, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell007 :
    qlt (185, 256) (463, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (185, 256) (463, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell008 :
    qlt (463, 640) (927, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (463, 640) (927, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_015_cell009 :
    qlt (927, 1280) (29, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (927, 1280) (29, 40)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_015 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_015_b = true := by
  simp only [q2F_vhi_015_b, cellsOK, root088_m3_q2F_vhi_015_cell000.1, root088_m3_q2F_vhi_015_cell000.2, root088_m3_q2F_vhi_015_cell001.1, root088_m3_q2F_vhi_015_cell001.2, root088_m3_q2F_vhi_015_cell002.1, root088_m3_q2F_vhi_015_cell002.2, root088_m3_q2F_vhi_015_cell003.1, root088_m3_q2F_vhi_015_cell003.2, root088_m3_q2F_vhi_015_cell004.1, root088_m3_q2F_vhi_015_cell004.2, root088_m3_q2F_vhi_015_cell005.1, root088_m3_q2F_vhi_015_cell005.2, root088_m3_q2F_vhi_015_cell006.1, root088_m3_q2F_vhi_015_cell006.2, root088_m3_q2F_vhi_015_cell007.1, root088_m3_q2F_vhi_015_cell007.2, root088_m3_q2F_vhi_015_cell008.1, root088_m3_q2F_vhi_015_cell008.2, root088_m3_q2F_vhi_015_cell009.1, root088_m3_q2F_vhi_015_cell009.2, Bool.true_and]

/-- Breakpoints of cells 160..169 of piece `vhi` (q = 2). -/
def q2F_vhi_016_b : List QF := [
  (29, 40), (929, 1280), (93, 128), (931, 1280),
  (233, 320), (933, 1280), (467, 640), (187, 256),
  (117, 160), (937, 1280), (469, 640)]

private theorem root088_m3_q2F_vhi_016_cell000 :
    qlt (29, 40) (929, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (29, 40) (929, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell001 :
    qlt (929, 1280) (93, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (929, 1280) (93, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell002 :
    qlt (93, 128) (931, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (93, 128) (931, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell003 :
    qlt (931, 1280) (233, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (931, 1280) (233, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell004 :
    qlt (233, 320) (933, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (233, 320) (933, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell005 :
    qlt (933, 1280) (467, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (933, 1280) (467, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell006 :
    qlt (467, 640) (187, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (467, 640) (187, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell007 :
    qlt (187, 256) (117, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (187, 256) (117, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell008 :
    qlt (117, 160) (937, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (117, 160) (937, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_016_cell009 :
    qlt (937, 1280) (469, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (937, 1280) (469, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_016 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_016_b = true := by
  simp only [q2F_vhi_016_b, cellsOK, root088_m3_q2F_vhi_016_cell000.1, root088_m3_q2F_vhi_016_cell000.2, root088_m3_q2F_vhi_016_cell001.1, root088_m3_q2F_vhi_016_cell001.2, root088_m3_q2F_vhi_016_cell002.1, root088_m3_q2F_vhi_016_cell002.2, root088_m3_q2F_vhi_016_cell003.1, root088_m3_q2F_vhi_016_cell003.2, root088_m3_q2F_vhi_016_cell004.1, root088_m3_q2F_vhi_016_cell004.2, root088_m3_q2F_vhi_016_cell005.1, root088_m3_q2F_vhi_016_cell005.2, root088_m3_q2F_vhi_016_cell006.1, root088_m3_q2F_vhi_016_cell006.2, root088_m3_q2F_vhi_016_cell007.1, root088_m3_q2F_vhi_016_cell007.2, root088_m3_q2F_vhi_016_cell008.1, root088_m3_q2F_vhi_016_cell008.2, root088_m3_q2F_vhi_016_cell009.1, root088_m3_q2F_vhi_016_cell009.2, Bool.true_and]

/-- Breakpoints of cells 170..179 of piece `vhi` (q = 2). -/
def q2F_vhi_017_b : List QF := [
  (469, 640), (939, 1280), (47, 64), (941, 1280),
  (471, 640), (943, 1280), (59, 80), (189, 256),
  (473, 640), (947, 1280), (237, 320)]

private theorem root088_m3_q2F_vhi_017_cell000 :
    qlt (469, 640) (939, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (469, 640) (939, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell001 :
    qlt (939, 1280) (47, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (939, 1280) (47, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell002 :
    qlt (47, 64) (941, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (47, 64) (941, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell003 :
    qlt (941, 1280) (471, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (941, 1280) (471, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell004 :
    qlt (471, 640) (943, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (471, 640) (943, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell005 :
    qlt (943, 1280) (59, 80) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (943, 1280) (59, 80)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell006 :
    qlt (59, 80) (189, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (59, 80) (189, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell007 :
    qlt (189, 256) (473, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (189, 256) (473, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell008 :
    qlt (473, 640) (947, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (473, 640) (947, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_017_cell009 :
    qlt (947, 1280) (237, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (947, 1280) (237, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_017 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_017_b = true := by
  simp only [q2F_vhi_017_b, cellsOK, root088_m3_q2F_vhi_017_cell000.1, root088_m3_q2F_vhi_017_cell000.2, root088_m3_q2F_vhi_017_cell001.1, root088_m3_q2F_vhi_017_cell001.2, root088_m3_q2F_vhi_017_cell002.1, root088_m3_q2F_vhi_017_cell002.2, root088_m3_q2F_vhi_017_cell003.1, root088_m3_q2F_vhi_017_cell003.2, root088_m3_q2F_vhi_017_cell004.1, root088_m3_q2F_vhi_017_cell004.2, root088_m3_q2F_vhi_017_cell005.1, root088_m3_q2F_vhi_017_cell005.2, root088_m3_q2F_vhi_017_cell006.1, root088_m3_q2F_vhi_017_cell006.2, root088_m3_q2F_vhi_017_cell007.1, root088_m3_q2F_vhi_017_cell007.2, root088_m3_q2F_vhi_017_cell008.1, root088_m3_q2F_vhi_017_cell008.2, root088_m3_q2F_vhi_017_cell009.1, root088_m3_q2F_vhi_017_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
