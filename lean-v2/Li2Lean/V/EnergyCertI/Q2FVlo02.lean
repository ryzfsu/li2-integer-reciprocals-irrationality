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

/-- Breakpoints of cells 120..129 of piece `vlo` (q = 2). -/
def q2F_vlo_012_b : List QF := [
  (1801, 25600), (18159, 256000), (4577, 64000), (18457, 256000),
  (9303, 128000), (3751, 51200), (2363, 32000), (19053, 256000),
  (9601, 128000), (19351, 256000), (39, 512)]

private theorem root088_m3_q2F_vlo_012_cell000 :
    qlt (1801, 25600) (18159, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1801, 25600) (18159, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell001 :
    qlt (18159, 256000) (4577, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18159, 256000) (4577, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell002 :
    qlt (4577, 64000) (18457, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4577, 64000) (18457, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell003 :
    qlt (18457, 256000) (9303, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18457, 256000) (9303, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell004 :
    qlt (9303, 128000) (3751, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9303, 128000) (3751, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell005 :
    qlt (3751, 51200) (2363, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3751, 51200) (2363, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell006 :
    qlt (2363, 32000) (19053, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2363, 32000) (19053, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell007 :
    qlt (19053, 256000) (9601, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19053, 256000) (9601, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell008 :
    qlt (9601, 128000) (19351, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9601, 128000) (19351, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_012_cell009 :
    qlt (19351, 256000) (39, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19351, 256000) (39, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_012 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_012_b = true := by
  simp only [q2F_vlo_012_b, cellsOK, root088_m3_q2F_vlo_012_cell000.1, root088_m3_q2F_vlo_012_cell000.2, root088_m3_q2F_vlo_012_cell001.1, root088_m3_q2F_vlo_012_cell001.2, root088_m3_q2F_vlo_012_cell002.1, root088_m3_q2F_vlo_012_cell002.2, root088_m3_q2F_vlo_012_cell003.1, root088_m3_q2F_vlo_012_cell003.2, root088_m3_q2F_vlo_012_cell004.1, root088_m3_q2F_vlo_012_cell004.2, root088_m3_q2F_vlo_012_cell005.1, root088_m3_q2F_vlo_012_cell005.2, root088_m3_q2F_vlo_012_cell006.1, root088_m3_q2F_vlo_012_cell006.2, root088_m3_q2F_vlo_012_cell007.1, root088_m3_q2F_vlo_012_cell007.2, root088_m3_q2F_vlo_012_cell008.1, root088_m3_q2F_vlo_012_cell008.2, root088_m3_q2F_vlo_012_cell009.1, root088_m3_q2F_vlo_012_cell009.2, Bool.true_and]

/-- Breakpoints of cells 130..139 of piece `vlo` (q = 2). -/
def q2F_vlo_013_b : List QF := [
  (39, 512), (19649, 256000), (9899, 128000), (19947, 256000),
  (157, 2000), (4049, 51200), (10197, 128000), (20543, 256000),
  (5173, 64000), (20841, 256000), (2099, 25600)]

private theorem root088_m3_q2F_vlo_013_cell000 :
    qlt (39, 512) (19649, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39, 512) (19649, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell001 :
    qlt (19649, 256000) (9899, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19649, 256000) (9899, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell002 :
    qlt (9899, 128000) (19947, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9899, 128000) (19947, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell003 :
    qlt (19947, 256000) (157, 2000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19947, 256000) (157, 2000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell004 :
    qlt (157, 2000) (4049, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (157, 2000) (4049, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell005 :
    qlt (4049, 51200) (10197, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4049, 51200) (10197, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell006 :
    qlt (10197, 128000) (20543, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10197, 128000) (20543, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell007 :
    qlt (20543, 256000) (5173, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20543, 256000) (5173, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell008 :
    qlt (5173, 64000) (20841, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5173, 64000) (20841, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_013_cell009 :
    qlt (20841, 256000) (2099, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20841, 256000) (2099, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_013 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_013_b = true := by
  simp only [q2F_vlo_013_b, cellsOK, root088_m3_q2F_vlo_013_cell000.1, root088_m3_q2F_vlo_013_cell000.2, root088_m3_q2F_vlo_013_cell001.1, root088_m3_q2F_vlo_013_cell001.2, root088_m3_q2F_vlo_013_cell002.1, root088_m3_q2F_vlo_013_cell002.2, root088_m3_q2F_vlo_013_cell003.1, root088_m3_q2F_vlo_013_cell003.2, root088_m3_q2F_vlo_013_cell004.1, root088_m3_q2F_vlo_013_cell004.2, root088_m3_q2F_vlo_013_cell005.1, root088_m3_q2F_vlo_013_cell005.2, root088_m3_q2F_vlo_013_cell006.1, root088_m3_q2F_vlo_013_cell006.2, root088_m3_q2F_vlo_013_cell007.1, root088_m3_q2F_vlo_013_cell007.2, root088_m3_q2F_vlo_013_cell008.1, root088_m3_q2F_vlo_013_cell008.2, root088_m3_q2F_vlo_013_cell009.1, root088_m3_q2F_vlo_013_cell009.2, Bool.true_and]

/-- Breakpoints of cells 140..149 of piece `vlo` (q = 2). -/
def q2F_vlo_014_b : List QF := [
  (2099, 25600), (21139, 256000), (2661, 32000), (21437, 256000),
  (10793, 128000), (4347, 51200), (5471, 64000), (22033, 256000),
  (11091, 128000), (22331, 256000), (281, 3200)]

private theorem root088_m3_q2F_vlo_014_cell000 :
    qlt (2099, 25600) (21139, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2099, 25600) (21139, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell001 :
    qlt (21139, 256000) (2661, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21139, 256000) (2661, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell002 :
    qlt (2661, 32000) (21437, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2661, 32000) (21437, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell003 :
    qlt (21437, 256000) (10793, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21437, 256000) (10793, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell004 :
    qlt (10793, 128000) (4347, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10793, 128000) (4347, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell005 :
    qlt (4347, 51200) (5471, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4347, 51200) (5471, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell006 :
    qlt (5471, 64000) (22033, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5471, 64000) (22033, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell007 :
    qlt (22033, 256000) (11091, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22033, 256000) (11091, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell008 :
    qlt (11091, 128000) (22331, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11091, 128000) (22331, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_014_cell009 :
    qlt (22331, 256000) (281, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22331, 256000) (281, 3200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_014 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_014_b = true := by
  simp only [q2F_vlo_014_b, cellsOK, root088_m3_q2F_vlo_014_cell000.1, root088_m3_q2F_vlo_014_cell000.2, root088_m3_q2F_vlo_014_cell001.1, root088_m3_q2F_vlo_014_cell001.2, root088_m3_q2F_vlo_014_cell002.1, root088_m3_q2F_vlo_014_cell002.2, root088_m3_q2F_vlo_014_cell003.1, root088_m3_q2F_vlo_014_cell003.2, root088_m3_q2F_vlo_014_cell004.1, root088_m3_q2F_vlo_014_cell004.2, root088_m3_q2F_vlo_014_cell005.1, root088_m3_q2F_vlo_014_cell005.2, root088_m3_q2F_vlo_014_cell006.1, root088_m3_q2F_vlo_014_cell006.2, root088_m3_q2F_vlo_014_cell007.1, root088_m3_q2F_vlo_014_cell007.2, root088_m3_q2F_vlo_014_cell008.1, root088_m3_q2F_vlo_014_cell008.2, root088_m3_q2F_vlo_014_cell009.1, root088_m3_q2F_vlo_014_cell009.2, Bool.true_and]

/-- Breakpoints of cells 150..159 of piece `vlo` (q = 2). -/
def q2F_vlo_015_b : List QF := [
  (281, 3200), (22629, 256000), (11389, 128000), (22927, 256000),
  (5769, 64000), (929, 10240), (11687, 128000), (23523, 256000),
  (2959, 32000), (23821, 256000), (2397, 25600)]

private theorem root088_m3_q2F_vlo_015_cell000 :
    qlt (281, 3200) (22629, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (281, 3200) (22629, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell001 :
    qlt (22629, 256000) (11389, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22629, 256000) (11389, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell002 :
    qlt (11389, 128000) (22927, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11389, 128000) (22927, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell003 :
    qlt (22927, 256000) (5769, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22927, 256000) (5769, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell004 :
    qlt (5769, 64000) (929, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5769, 64000) (929, 10240)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell005 :
    qlt (929, 10240) (11687, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (929, 10240) (11687, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell006 :
    qlt (11687, 128000) (23523, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11687, 128000) (23523, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell007 :
    qlt (23523, 256000) (2959, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23523, 256000) (2959, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell008 :
    qlt (2959, 32000) (23821, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2959, 32000) (23821, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_015_cell009 :
    qlt (23821, 256000) (2397, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (23821, 256000) (2397, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_015 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_015_b = true := by
  simp only [q2F_vlo_015_b, cellsOK, root088_m3_q2F_vlo_015_cell000.1, root088_m3_q2F_vlo_015_cell000.2, root088_m3_q2F_vlo_015_cell001.1, root088_m3_q2F_vlo_015_cell001.2, root088_m3_q2F_vlo_015_cell002.1, root088_m3_q2F_vlo_015_cell002.2, root088_m3_q2F_vlo_015_cell003.1, root088_m3_q2F_vlo_015_cell003.2, root088_m3_q2F_vlo_015_cell004.1, root088_m3_q2F_vlo_015_cell004.2, root088_m3_q2F_vlo_015_cell005.1, root088_m3_q2F_vlo_015_cell005.2, root088_m3_q2F_vlo_015_cell006.1, root088_m3_q2F_vlo_015_cell006.2, root088_m3_q2F_vlo_015_cell007.1, root088_m3_q2F_vlo_015_cell007.2, root088_m3_q2F_vlo_015_cell008.1, root088_m3_q2F_vlo_015_cell008.2, root088_m3_q2F_vlo_015_cell009.1, root088_m3_q2F_vlo_015_cell009.2, Bool.true_and]

/-- Breakpoints of cells 160..169 of piece `vlo` (q = 2). -/
def q2F_vlo_016_b : List QF := [
  (2397, 25600), (24119, 256000), (6067, 64000), (24417, 256000),
  (12283, 128000), (4943, 51200), (777, 8000), (25013, 256000),
  (12581, 128000), (25311, 256000), (1273, 12800)]

private theorem root088_m3_q2F_vlo_016_cell000 :
    qlt (2397, 25600) (24119, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2397, 25600) (24119, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell001 :
    qlt (24119, 256000) (6067, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24119, 256000) (6067, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell002 :
    qlt (6067, 64000) (24417, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6067, 64000) (24417, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell003 :
    qlt (24417, 256000) (12283, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (24417, 256000) (12283, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell004 :
    qlt (12283, 128000) (4943, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12283, 128000) (4943, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell005 :
    qlt (4943, 51200) (777, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4943, 51200) (777, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell006 :
    qlt (777, 8000) (25013, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (777, 8000) (25013, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell007 :
    qlt (25013, 256000) (12581, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25013, 256000) (12581, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell008 :
    qlt (12581, 128000) (25311, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12581, 128000) (25311, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_016_cell009 :
    qlt (25311, 256000) (1273, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25311, 256000) (1273, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_016 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_016_b = true := by
  simp only [q2F_vlo_016_b, cellsOK, root088_m3_q2F_vlo_016_cell000.1, root088_m3_q2F_vlo_016_cell000.2, root088_m3_q2F_vlo_016_cell001.1, root088_m3_q2F_vlo_016_cell001.2, root088_m3_q2F_vlo_016_cell002.1, root088_m3_q2F_vlo_016_cell002.2, root088_m3_q2F_vlo_016_cell003.1, root088_m3_q2F_vlo_016_cell003.2, root088_m3_q2F_vlo_016_cell004.1, root088_m3_q2F_vlo_016_cell004.2, root088_m3_q2F_vlo_016_cell005.1, root088_m3_q2F_vlo_016_cell005.2, root088_m3_q2F_vlo_016_cell006.1, root088_m3_q2F_vlo_016_cell006.2, root088_m3_q2F_vlo_016_cell007.1, root088_m3_q2F_vlo_016_cell007.2, root088_m3_q2F_vlo_016_cell008.1, root088_m3_q2F_vlo_016_cell008.2, root088_m3_q2F_vlo_016_cell009.1, root088_m3_q2F_vlo_016_cell009.2, Bool.true_and]

/-- Breakpoints of cells 170..179 of piece `vlo` (q = 2). -/
def q2F_vlo_017_b : List QF := [
  (1273, 12800), (25609, 256000), (12879, 128000), (25907, 256000),
  (3257, 32000), (5241, 51200), (13177, 128000), (26503, 256000),
  (6663, 64000), (26801, 256000), (539, 5120)]

private theorem root088_m3_q2F_vlo_017_cell000 :
    qlt (1273, 12800) (25609, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1273, 12800) (25609, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell001 :
    qlt (25609, 256000) (12879, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25609, 256000) (12879, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell002 :
    qlt (12879, 128000) (25907, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12879, 128000) (25907, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell003 :
    qlt (25907, 256000) (3257, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (25907, 256000) (3257, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell004 :
    qlt (3257, 32000) (5241, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3257, 32000) (5241, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell005 :
    qlt (5241, 51200) (13177, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5241, 51200) (13177, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell006 :
    qlt (13177, 128000) (26503, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13177, 128000) (26503, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell007 :
    qlt (26503, 256000) (6663, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26503, 256000) (6663, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell008 :
    qlt (6663, 64000) (26801, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6663, 64000) (26801, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_017_cell009 :
    qlt (26801, 256000) (539, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (26801, 256000) (539, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_017 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_017_b = true := by
  simp only [q2F_vlo_017_b, cellsOK, root088_m3_q2F_vlo_017_cell000.1, root088_m3_q2F_vlo_017_cell000.2, root088_m3_q2F_vlo_017_cell001.1, root088_m3_q2F_vlo_017_cell001.2, root088_m3_q2F_vlo_017_cell002.1, root088_m3_q2F_vlo_017_cell002.2, root088_m3_q2F_vlo_017_cell003.1, root088_m3_q2F_vlo_017_cell003.2, root088_m3_q2F_vlo_017_cell004.1, root088_m3_q2F_vlo_017_cell004.2, root088_m3_q2F_vlo_017_cell005.1, root088_m3_q2F_vlo_017_cell005.2, root088_m3_q2F_vlo_017_cell006.1, root088_m3_q2F_vlo_017_cell006.2, root088_m3_q2F_vlo_017_cell007.1, root088_m3_q2F_vlo_017_cell007.2, root088_m3_q2F_vlo_017_cell008.1, root088_m3_q2F_vlo_017_cell008.2, root088_m3_q2F_vlo_017_cell009.1, root088_m3_q2F_vlo_017_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
