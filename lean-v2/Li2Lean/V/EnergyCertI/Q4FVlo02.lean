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

/-- Breakpoints of cells 140..149 of piece `vlo` (q = 4). -/
def q4F_vlo_014_b : List QF := [
  (10793, 128000), (4347, 51200), (5471, 64000), (22033, 256000),
  (11091, 128000), (22331, 256000), (281, 3200), (22629, 256000),
  (11389, 128000), (22927, 256000), (5769, 64000)]

private theorem root088_m3_q4F_vlo_014_cell000 :
    qlt (10793, 128000) (4347, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (10793, 128000) (4347, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell001 :
    qlt (4347, 51200) (5471, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4347, 51200) (5471, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell002 :
    qlt (5471, 64000) (22033, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5471, 64000) (22033, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell003 :
    qlt (22033, 256000) (11091, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22033, 256000) (11091, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell004 :
    qlt (11091, 128000) (22331, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11091, 128000) (22331, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell005 :
    qlt (22331, 256000) (281, 3200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22331, 256000) (281, 3200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell006 :
    qlt (281, 3200) (22629, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (281, 3200) (22629, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell007 :
    qlt (22629, 256000) (11389, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22629, 256000) (11389, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell008 :
    qlt (11389, 128000) (22927, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11389, 128000) (22927, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_014_cell009 :
    qlt (22927, 256000) (5769, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (22927, 256000) (5769, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_014 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_014_b = true := by
  simp only [q4F_vlo_014_b, cellsOK, root088_m3_q4F_vlo_014_cell000.1, root088_m3_q4F_vlo_014_cell000.2, root088_m3_q4F_vlo_014_cell001.1, root088_m3_q4F_vlo_014_cell001.2, root088_m3_q4F_vlo_014_cell002.1, root088_m3_q4F_vlo_014_cell002.2, root088_m3_q4F_vlo_014_cell003.1, root088_m3_q4F_vlo_014_cell003.2, root088_m3_q4F_vlo_014_cell004.1, root088_m3_q4F_vlo_014_cell004.2, root088_m3_q4F_vlo_014_cell005.1, root088_m3_q4F_vlo_014_cell005.2, root088_m3_q4F_vlo_014_cell006.1, root088_m3_q4F_vlo_014_cell006.2, root088_m3_q4F_vlo_014_cell007.1, root088_m3_q4F_vlo_014_cell007.2, root088_m3_q4F_vlo_014_cell008.1, root088_m3_q4F_vlo_014_cell008.2, root088_m3_q4F_vlo_014_cell009.1, root088_m3_q4F_vlo_014_cell009.2, Bool.true_and]

/-- Breakpoints of cells 150..159 of piece `vlo` (q = 4). -/
def q4F_vlo_015_b : List QF := [
  (5769, 64000), (929, 10240), (11687, 128000), (23523, 256000),
  (2959, 32000), (23821, 256000), (2397, 25600), (24119, 256000),
  (6067, 64000), (24417, 256000), (12283, 128000)]

private theorem root088_m3_q4F_vlo_015_cell000 :
    qlt (5769, 64000) (929, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5769, 64000) (929, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell001 :
    qlt (929, 10240) (11687, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (929, 10240) (11687, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell002 :
    qlt (11687, 128000) (23523, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11687, 128000) (23523, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell003 :
    qlt (23523, 256000) (2959, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23523, 256000) (2959, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell004 :
    qlt (2959, 32000) (23821, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2959, 32000) (23821, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell005 :
    qlt (23821, 256000) (2397, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (23821, 256000) (2397, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell006 :
    qlt (2397, 25600) (24119, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2397, 25600) (24119, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell007 :
    qlt (24119, 256000) (6067, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24119, 256000) (6067, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell008 :
    qlt (6067, 64000) (24417, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6067, 64000) (24417, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_015_cell009 :
    qlt (24417, 256000) (12283, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (24417, 256000) (12283, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_015 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_015_b = true := by
  simp only [q4F_vlo_015_b, cellsOK, root088_m3_q4F_vlo_015_cell000.1, root088_m3_q4F_vlo_015_cell000.2, root088_m3_q4F_vlo_015_cell001.1, root088_m3_q4F_vlo_015_cell001.2, root088_m3_q4F_vlo_015_cell002.1, root088_m3_q4F_vlo_015_cell002.2, root088_m3_q4F_vlo_015_cell003.1, root088_m3_q4F_vlo_015_cell003.2, root088_m3_q4F_vlo_015_cell004.1, root088_m3_q4F_vlo_015_cell004.2, root088_m3_q4F_vlo_015_cell005.1, root088_m3_q4F_vlo_015_cell005.2, root088_m3_q4F_vlo_015_cell006.1, root088_m3_q4F_vlo_015_cell006.2, root088_m3_q4F_vlo_015_cell007.1, root088_m3_q4F_vlo_015_cell007.2, root088_m3_q4F_vlo_015_cell008.1, root088_m3_q4F_vlo_015_cell008.2, root088_m3_q4F_vlo_015_cell009.1, root088_m3_q4F_vlo_015_cell009.2, Bool.true_and]

/-- Breakpoints of cells 160..169 of piece `vlo` (q = 4). -/
def q4F_vlo_016_b : List QF := [
  (12283, 128000), (4943, 51200), (777, 8000), (25013, 256000),
  (12581, 128000), (25311, 256000), (1273, 12800), (25609, 256000),
  (12879, 128000), (25907, 256000), (3257, 32000)]

private theorem root088_m3_q4F_vlo_016_cell000 :
    qlt (12283, 128000) (4943, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12283, 128000) (4943, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell001 :
    qlt (4943, 51200) (777, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4943, 51200) (777, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell002 :
    qlt (777, 8000) (25013, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (777, 8000) (25013, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell003 :
    qlt (25013, 256000) (12581, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25013, 256000) (12581, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell004 :
    qlt (12581, 128000) (25311, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12581, 128000) (25311, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell005 :
    qlt (25311, 256000) (1273, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25311, 256000) (1273, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell006 :
    qlt (1273, 12800) (25609, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1273, 12800) (25609, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell007 :
    qlt (25609, 256000) (12879, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25609, 256000) (12879, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell008 :
    qlt (12879, 128000) (25907, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12879, 128000) (25907, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_016_cell009 :
    qlt (25907, 256000) (3257, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (25907, 256000) (3257, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_016 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_016_b = true := by
  simp only [q4F_vlo_016_b, cellsOK, root088_m3_q4F_vlo_016_cell000.1, root088_m3_q4F_vlo_016_cell000.2, root088_m3_q4F_vlo_016_cell001.1, root088_m3_q4F_vlo_016_cell001.2, root088_m3_q4F_vlo_016_cell002.1, root088_m3_q4F_vlo_016_cell002.2, root088_m3_q4F_vlo_016_cell003.1, root088_m3_q4F_vlo_016_cell003.2, root088_m3_q4F_vlo_016_cell004.1, root088_m3_q4F_vlo_016_cell004.2, root088_m3_q4F_vlo_016_cell005.1, root088_m3_q4F_vlo_016_cell005.2, root088_m3_q4F_vlo_016_cell006.1, root088_m3_q4F_vlo_016_cell006.2, root088_m3_q4F_vlo_016_cell007.1, root088_m3_q4F_vlo_016_cell007.2, root088_m3_q4F_vlo_016_cell008.1, root088_m3_q4F_vlo_016_cell008.2, root088_m3_q4F_vlo_016_cell009.1, root088_m3_q4F_vlo_016_cell009.2, Bool.true_and]

/-- Breakpoints of cells 170..179 of piece `vlo` (q = 4). -/
def q4F_vlo_017_b : List QF := [
  (3257, 32000), (5241, 51200), (13177, 128000), (26503, 256000),
  (6663, 64000), (26801, 256000), (539, 5120), (27099, 256000),
  (1703, 16000), (27397, 256000), (13773, 128000)]

private theorem root088_m3_q4F_vlo_017_cell000 :
    qlt (3257, 32000) (5241, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3257, 32000) (5241, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell001 :
    qlt (5241, 51200) (13177, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5241, 51200) (13177, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell002 :
    qlt (13177, 128000) (26503, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13177, 128000) (26503, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell003 :
    qlt (26503, 256000) (6663, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26503, 256000) (6663, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell004 :
    qlt (6663, 64000) (26801, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6663, 64000) (26801, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell005 :
    qlt (26801, 256000) (539, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (26801, 256000) (539, 5120)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell006 :
    qlt (539, 5120) (27099, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (539, 5120) (27099, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell007 :
    qlt (27099, 256000) (1703, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27099, 256000) (1703, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell008 :
    qlt (1703, 16000) (27397, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1703, 16000) (27397, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_017_cell009 :
    qlt (27397, 256000) (13773, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27397, 256000) (13773, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_017 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_017_b = true := by
  simp only [q4F_vlo_017_b, cellsOK, root088_m3_q4F_vlo_017_cell000.1, root088_m3_q4F_vlo_017_cell000.2, root088_m3_q4F_vlo_017_cell001.1, root088_m3_q4F_vlo_017_cell001.2, root088_m3_q4F_vlo_017_cell002.1, root088_m3_q4F_vlo_017_cell002.2, root088_m3_q4F_vlo_017_cell003.1, root088_m3_q4F_vlo_017_cell003.2, root088_m3_q4F_vlo_017_cell004.1, root088_m3_q4F_vlo_017_cell004.2, root088_m3_q4F_vlo_017_cell005.1, root088_m3_q4F_vlo_017_cell005.2, root088_m3_q4F_vlo_017_cell006.1, root088_m3_q4F_vlo_017_cell006.2, root088_m3_q4F_vlo_017_cell007.1, root088_m3_q4F_vlo_017_cell007.2, root088_m3_q4F_vlo_017_cell008.1, root088_m3_q4F_vlo_017_cell008.2, root088_m3_q4F_vlo_017_cell009.1, root088_m3_q4F_vlo_017_cell009.2, Bool.true_and]

/-- Breakpoints of cells 180..189 of piece `vlo` (q = 4). -/
def q4F_vlo_018_b : List QF := [
  (13773, 128000), (5539, 51200), (6961, 64000), (27993, 256000),
  (14071, 128000), (28291, 256000), (711, 6400), (28589, 256000),
  (14369, 128000), (28887, 256000), (7259, 64000)]

private theorem root088_m3_q4F_vlo_018_cell000 :
    qlt (13773, 128000) (5539, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13773, 128000) (5539, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell001 :
    qlt (5539, 51200) (6961, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5539, 51200) (6961, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell002 :
    qlt (6961, 64000) (27993, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6961, 64000) (27993, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell003 :
    qlt (27993, 256000) (14071, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (27993, 256000) (14071, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell004 :
    qlt (14071, 128000) (28291, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14071, 128000) (28291, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell005 :
    qlt (28291, 256000) (711, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28291, 256000) (711, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell006 :
    qlt (711, 6400) (28589, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (711, 6400) (28589, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell007 :
    qlt (28589, 256000) (14369, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28589, 256000) (14369, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell008 :
    qlt (14369, 128000) (28887, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14369, 128000) (28887, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_018_cell009 :
    qlt (28887, 256000) (7259, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (28887, 256000) (7259, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_018 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_018_b = true := by
  simp only [q4F_vlo_018_b, cellsOK, root088_m3_q4F_vlo_018_cell000.1, root088_m3_q4F_vlo_018_cell000.2, root088_m3_q4F_vlo_018_cell001.1, root088_m3_q4F_vlo_018_cell001.2, root088_m3_q4F_vlo_018_cell002.1, root088_m3_q4F_vlo_018_cell002.2, root088_m3_q4F_vlo_018_cell003.1, root088_m3_q4F_vlo_018_cell003.2, root088_m3_q4F_vlo_018_cell004.1, root088_m3_q4F_vlo_018_cell004.2, root088_m3_q4F_vlo_018_cell005.1, root088_m3_q4F_vlo_018_cell005.2, root088_m3_q4F_vlo_018_cell006.1, root088_m3_q4F_vlo_018_cell006.2, root088_m3_q4F_vlo_018_cell007.1, root088_m3_q4F_vlo_018_cell007.2, root088_m3_q4F_vlo_018_cell008.1, root088_m3_q4F_vlo_018_cell008.2, root088_m3_q4F_vlo_018_cell009.1, root088_m3_q4F_vlo_018_cell009.2, Bool.true_and]

/-- Breakpoints of cells 190..199 of piece `vlo` (q = 4). -/
def q4F_vlo_019_b : List QF := [
  (7259, 64000), (5837, 51200), (14667, 128000), (29483, 256000),
  (463, 4000), (29781, 256000), (2993, 25600), (30079, 256000),
  (7557, 64000), (30377, 256000), (15263, 128000)]

private theorem root088_m3_q4F_vlo_019_cell000 :
    qlt (7259, 64000) (5837, 51200) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7259, 64000) (5837, 51200)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell001 :
    qlt (5837, 51200) (14667, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (5837, 51200) (14667, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell002 :
    qlt (14667, 128000) (29483, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (14667, 128000) (29483, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell003 :
    qlt (29483, 256000) (463, 4000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29483, 256000) (463, 4000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell004 :
    qlt (463, 4000) (29781, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (463, 4000) (29781, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell005 :
    qlt (29781, 256000) (2993, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29781, 256000) (2993, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell006 :
    qlt (2993, 25600) (30079, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (2993, 25600) (30079, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell007 :
    qlt (30079, 256000) (7557, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30079, 256000) (7557, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell008 :
    qlt (7557, 64000) (30377, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7557, 64000) (30377, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_019_cell009 :
    qlt (30377, 256000) (15263, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30377, 256000) (15263, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_019 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_019_b = true := by
  simp only [q4F_vlo_019_b, cellsOK, root088_m3_q4F_vlo_019_cell000.1, root088_m3_q4F_vlo_019_cell000.2, root088_m3_q4F_vlo_019_cell001.1, root088_m3_q4F_vlo_019_cell001.2, root088_m3_q4F_vlo_019_cell002.1, root088_m3_q4F_vlo_019_cell002.2, root088_m3_q4F_vlo_019_cell003.1, root088_m3_q4F_vlo_019_cell003.2, root088_m3_q4F_vlo_019_cell004.1, root088_m3_q4F_vlo_019_cell004.2, root088_m3_q4F_vlo_019_cell005.1, root088_m3_q4F_vlo_019_cell005.2, root088_m3_q4F_vlo_019_cell006.1, root088_m3_q4F_vlo_019_cell006.2, root088_m3_q4F_vlo_019_cell007.1, root088_m3_q4F_vlo_019_cell007.2, root088_m3_q4F_vlo_019_cell008.1, root088_m3_q4F_vlo_019_cell008.2, root088_m3_q4F_vlo_019_cell009.1, root088_m3_q4F_vlo_019_cell009.2, Bool.true_and]

/-- Breakpoints of cells 200..209 of piece `vlo` (q = 4). -/
def q4F_vlo_020_b : List QF := [
  (15263, 128000), (1227, 10240), (3853, 32000), (30973, 256000),
  (15561, 128000), (31271, 256000), (1571, 12800), (31569, 256000),
  (15859, 128000), (31867, 256000), (2001, 16000)]

private theorem root088_m3_q4F_vlo_020_cell000 :
    qlt (15263, 128000) (1227, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15263, 128000) (1227, 10240)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell001 :
    qlt (1227, 10240) (3853, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1227, 10240) (3853, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell002 :
    qlt (3853, 32000) (30973, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3853, 32000) (30973, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell003 :
    qlt (30973, 256000) (15561, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30973, 256000) (15561, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell004 :
    qlt (15561, 128000) (31271, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15561, 128000) (31271, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell005 :
    qlt (31271, 256000) (1571, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31271, 256000) (1571, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell006 :
    qlt (1571, 12800) (31569, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1571, 12800) (31569, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell007 :
    qlt (31569, 256000) (15859, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31569, 256000) (15859, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell008 :
    qlt (15859, 128000) (31867, 256000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15859, 128000) (31867, 256000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_020_cell009 :
    qlt (31867, 256000) (2001, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31867, 256000) (2001, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_020 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_020_b = true := by
  simp only [q4F_vlo_020_b, cellsOK, root088_m3_q4F_vlo_020_cell000.1, root088_m3_q4F_vlo_020_cell000.2, root088_m3_q4F_vlo_020_cell001.1, root088_m3_q4F_vlo_020_cell001.2, root088_m3_q4F_vlo_020_cell002.1, root088_m3_q4F_vlo_020_cell002.2, root088_m3_q4F_vlo_020_cell003.1, root088_m3_q4F_vlo_020_cell003.2, root088_m3_q4F_vlo_020_cell004.1, root088_m3_q4F_vlo_020_cell004.2, root088_m3_q4F_vlo_020_cell005.1, root088_m3_q4F_vlo_020_cell005.2, root088_m3_q4F_vlo_020_cell006.1, root088_m3_q4F_vlo_020_cell006.2, root088_m3_q4F_vlo_020_cell007.1, root088_m3_q4F_vlo_020_cell007.2, root088_m3_q4F_vlo_020_cell008.1, root088_m3_q4F_vlo_020_cell008.2, root088_m3_q4F_vlo_020_cell009.1, root088_m3_q4F_vlo_020_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
