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

/-- Breakpoints of cells 0..24 of piece `x` (q = 2). -/
def q2F_x_000_b : List QF := [
  (1, 250), (281, 8000), (1373, 32000), (811, 16000),
  (3493, 64000), (1871, 32000), (7733, 128000), (3991, 64000),
  (8231, 128000), (53, 800), (8729, 128000), (17707, 256000),
  (4489, 64000), (3641, 51200), (9227, 128000), (18703, 256000),
  (2369, 32000), (19201, 256000), (389, 5120), (19699, 256000),
  (4987, 64000), (20197, 256000), (10223, 128000), (4139, 51200),
  (41639, 512000), (1309, 16000)]

private theorem root088_m3_q2F_x_000_cell000 :
    qlt (1, 250) (281, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1, 250) (281, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell001 :
    qlt (281, 8000) (1373, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (281, 8000) (1373, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell002 :
    qlt (1373, 32000) (811, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1373, 32000) (811, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell003 :
    qlt (811, 16000) (3493, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (811, 16000) (3493, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell004 :
    qlt (3493, 64000) (1871, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3493, 64000) (1871, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell005 :
    qlt (1871, 32000) (7733, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1871, 32000) (7733, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell006 :
    qlt (7733, 128000) (3991, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7733, 128000) (3991, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell007 :
    qlt (3991, 64000) (8231, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3991, 64000) (8231, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell008 :
    qlt (8231, 128000) (53, 800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8231, 128000) (53, 800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell009 :
    qlt (53, 800) (8729, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (53, 800) (8729, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell010 :
    qlt (8729, 128000) (17707, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8729, 128000) (17707, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell011 :
    qlt (17707, 256000) (4489, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17707, 256000) (4489, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell012 :
    qlt (4489, 64000) (3641, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4489, 64000) (3641, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell013 :
    qlt (3641, 51200) (9227, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3641, 51200) (9227, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell014 :
    qlt (9227, 128000) (18703, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9227, 128000) (18703, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell015 :
    qlt (18703, 256000) (2369, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18703, 256000) (2369, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell016 :
    qlt (2369, 32000) (19201, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2369, 32000) (19201, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell017 :
    qlt (19201, 256000) (389, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19201, 256000) (389, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell018 :
    qlt (389, 5120) (19699, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (389, 5120) (19699, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell019 :
    qlt (19699, 256000) (4987, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19699, 256000) (4987, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell020 :
    qlt (4987, 64000) (20197, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4987, 64000) (20197, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell021 :
    qlt (20197, 256000) (10223, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20197, 256000) (10223, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell022 :
    qlt (10223, 128000) (4139, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10223, 128000) (4139, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell023 :
    qlt (4139, 51200) (41639, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4139, 51200) (41639, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_000_cell024 :
    qlt (41639, 512000) (1309, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41639, 512000) (1309, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_000 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_000_b = true := by
  simp only [q2F_x_000_b, cellsOK, root088_m3_q2F_x_000_cell000.1, root088_m3_q2F_x_000_cell000.2, root088_m3_q2F_x_000_cell001.1, root088_m3_q2F_x_000_cell001.2, root088_m3_q2F_x_000_cell002.1, root088_m3_q2F_x_000_cell002.2, root088_m3_q2F_x_000_cell003.1, root088_m3_q2F_x_000_cell003.2, root088_m3_q2F_x_000_cell004.1, root088_m3_q2F_x_000_cell004.2, root088_m3_q2F_x_000_cell005.1, root088_m3_q2F_x_000_cell005.2, root088_m3_q2F_x_000_cell006.1, root088_m3_q2F_x_000_cell006.2, root088_m3_q2F_x_000_cell007.1, root088_m3_q2F_x_000_cell007.2, root088_m3_q2F_x_000_cell008.1, root088_m3_q2F_x_000_cell008.2, root088_m3_q2F_x_000_cell009.1, root088_m3_q2F_x_000_cell009.2, root088_m3_q2F_x_000_cell010.1, root088_m3_q2F_x_000_cell010.2, root088_m3_q2F_x_000_cell011.1, root088_m3_q2F_x_000_cell011.2, root088_m3_q2F_x_000_cell012.1, root088_m3_q2F_x_000_cell012.2, root088_m3_q2F_x_000_cell013.1, root088_m3_q2F_x_000_cell013.2, root088_m3_q2F_x_000_cell014.1, root088_m3_q2F_x_000_cell014.2, root088_m3_q2F_x_000_cell015.1, root088_m3_q2F_x_000_cell015.2, root088_m3_q2F_x_000_cell016.1, root088_m3_q2F_x_000_cell016.2, root088_m3_q2F_x_000_cell017.1, root088_m3_q2F_x_000_cell017.2, root088_m3_q2F_x_000_cell018.1, root088_m3_q2F_x_000_cell018.2, root088_m3_q2F_x_000_cell019.1, root088_m3_q2F_x_000_cell019.2, root088_m3_q2F_x_000_cell020.1, root088_m3_q2F_x_000_cell020.2, root088_m3_q2F_x_000_cell021.1, root088_m3_q2F_x_000_cell021.2, root088_m3_q2F_x_000_cell022.1, root088_m3_q2F_x_000_cell022.2, root088_m3_q2F_x_000_cell023.1, root088_m3_q2F_x_000_cell023.2, root088_m3_q2F_x_000_cell024.1, root088_m3_q2F_x_000_cell024.2, Bool.true_and]

/-- Breakpoints of cells 25..49 of piece `x` (q = 2). -/
def q2F_x_001_b : List QF := [
  (1309, 16000), (42137, 512000), (21193, 256000), (10721, 128000),
  (21691, 256000), (1097, 12800), (22189, 256000), (11219, 128000),
  (22687, 256000), (2867, 32000), (4637, 51200), (11717, 128000),
  (23683, 256000), (5983, 64000), (24181, 256000), (2443, 25600),
  (24679, 256000), (779, 8000), (25177, 256000), (12713, 128000),
  (1027, 10240), (6481, 64000), (26173, 256000), (13211, 128000),
  (26671, 256000), (673, 6400)]

private theorem root088_m3_q2F_x_001_cell000 :
    qlt (1309, 16000) (42137, 512000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1309, 16000) (42137, 512000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell001 :
    qlt (42137, 512000) (21193, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (42137, 512000) (21193, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell002 :
    qlt (21193, 256000) (10721, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21193, 256000) (10721, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell003 :
    qlt (10721, 128000) (21691, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10721, 128000) (21691, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell004 :
    qlt (21691, 256000) (1097, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21691, 256000) (1097, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell005 :
    qlt (1097, 12800) (22189, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1097, 12800) (22189, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell006 :
    qlt (22189, 256000) (11219, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22189, 256000) (11219, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell007 :
    qlt (11219, 128000) (22687, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11219, 128000) (22687, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell008 :
    qlt (22687, 256000) (2867, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22687, 256000) (2867, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell009 :
    qlt (2867, 32000) (4637, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2867, 32000) (4637, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell010 :
    qlt (4637, 51200) (11717, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4637, 51200) (11717, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell011 :
    qlt (11717, 128000) (23683, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11717, 128000) (23683, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell012 :
    qlt (23683, 256000) (5983, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23683, 256000) (5983, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell013 :
    qlt (5983, 64000) (24181, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5983, 64000) (24181, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell014 :
    qlt (24181, 256000) (2443, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24181, 256000) (2443, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell015 :
    qlt (2443, 25600) (24679, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2443, 25600) (24679, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell016 :
    qlt (24679, 256000) (779, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24679, 256000) (779, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell017 :
    qlt (779, 8000) (25177, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (779, 8000) (25177, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell018 :
    qlt (25177, 256000) (12713, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (25177, 256000) (12713, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell019 :
    qlt (12713, 128000) (1027, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12713, 128000) (1027, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell020 :
    qlt (1027, 10240) (6481, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1027, 10240) (6481, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell021 :
    qlt (6481, 64000) (26173, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6481, 64000) (26173, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell022 :
    qlt (26173, 256000) (13211, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26173, 256000) (13211, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell023 :
    qlt (13211, 128000) (26671, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13211, 128000) (26671, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_001_cell024 :
    qlt (26671, 256000) (673, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26671, 256000) (673, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_001 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_001_b = true := by
  simp only [q2F_x_001_b, cellsOK, root088_m3_q2F_x_001_cell000.1, root088_m3_q2F_x_001_cell000.2, root088_m3_q2F_x_001_cell001.1, root088_m3_q2F_x_001_cell001.2, root088_m3_q2F_x_001_cell002.1, root088_m3_q2F_x_001_cell002.2, root088_m3_q2F_x_001_cell003.1, root088_m3_q2F_x_001_cell003.2, root088_m3_q2F_x_001_cell004.1, root088_m3_q2F_x_001_cell004.2, root088_m3_q2F_x_001_cell005.1, root088_m3_q2F_x_001_cell005.2, root088_m3_q2F_x_001_cell006.1, root088_m3_q2F_x_001_cell006.2, root088_m3_q2F_x_001_cell007.1, root088_m3_q2F_x_001_cell007.2, root088_m3_q2F_x_001_cell008.1, root088_m3_q2F_x_001_cell008.2, root088_m3_q2F_x_001_cell009.1, root088_m3_q2F_x_001_cell009.2, root088_m3_q2F_x_001_cell010.1, root088_m3_q2F_x_001_cell010.2, root088_m3_q2F_x_001_cell011.1, root088_m3_q2F_x_001_cell011.2, root088_m3_q2F_x_001_cell012.1, root088_m3_q2F_x_001_cell012.2, root088_m3_q2F_x_001_cell013.1, root088_m3_q2F_x_001_cell013.2, root088_m3_q2F_x_001_cell014.1, root088_m3_q2F_x_001_cell014.2, root088_m3_q2F_x_001_cell015.1, root088_m3_q2F_x_001_cell015.2, root088_m3_q2F_x_001_cell016.1, root088_m3_q2F_x_001_cell016.2, root088_m3_q2F_x_001_cell017.1, root088_m3_q2F_x_001_cell017.2, root088_m3_q2F_x_001_cell018.1, root088_m3_q2F_x_001_cell018.2, root088_m3_q2F_x_001_cell019.1, root088_m3_q2F_x_001_cell019.2, root088_m3_q2F_x_001_cell020.1, root088_m3_q2F_x_001_cell020.2, root088_m3_q2F_x_001_cell021.1, root088_m3_q2F_x_001_cell021.2, root088_m3_q2F_x_001_cell022.1, root088_m3_q2F_x_001_cell022.2, root088_m3_q2F_x_001_cell023.1, root088_m3_q2F_x_001_cell023.2, root088_m3_q2F_x_001_cell024.1, root088_m3_q2F_x_001_cell024.2, Bool.true_and]

/-- Breakpoints of cells 50..74 of piece `x` (q = 2). -/
def q2F_x_002_b : List QF := [
  (673, 6400), (27169, 256000), (13709, 128000), (27667, 256000),
  (6979, 64000), (5633, 51200), (14207, 128000), (28663, 256000),
  (1807, 16000), (29161, 256000), (2941, 25600), (29659, 256000),
  (7477, 64000), (30157, 256000), (15203, 128000), (6131, 51200),
  (3863, 32000), (31153, 256000), (15701, 128000), (31651, 256000),
  (319, 2560), (32149, 256000), (16199, 128000), (32647, 256000),
  (257, 2000), (6629, 51200)]

private theorem root088_m3_q2F_x_002_cell000 :
    qlt (673, 6400) (27169, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (673, 6400) (27169, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell001 :
    qlt (27169, 256000) (13709, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (27169, 256000) (13709, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell002 :
    qlt (13709, 128000) (27667, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13709, 128000) (27667, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell003 :
    qlt (27667, 256000) (6979, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (27667, 256000) (6979, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell004 :
    qlt (6979, 64000) (5633, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6979, 64000) (5633, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell005 :
    qlt (5633, 51200) (14207, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5633, 51200) (14207, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell006 :
    qlt (14207, 128000) (28663, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (14207, 128000) (28663, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell007 :
    qlt (28663, 256000) (1807, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (28663, 256000) (1807, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell008 :
    qlt (1807, 16000) (29161, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1807, 16000) (29161, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell009 :
    qlt (29161, 256000) (2941, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (29161, 256000) (2941, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell010 :
    qlt (2941, 25600) (29659, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2941, 25600) (29659, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell011 :
    qlt (29659, 256000) (7477, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (29659, 256000) (7477, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell012 :
    qlt (7477, 64000) (30157, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7477, 64000) (30157, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell013 :
    qlt (30157, 256000) (15203, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (30157, 256000) (15203, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell014 :
    qlt (15203, 128000) (6131, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (15203, 128000) (6131, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell015 :
    qlt (6131, 51200) (3863, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6131, 51200) (3863, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell016 :
    qlt (3863, 32000) (31153, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3863, 32000) (31153, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell017 :
    qlt (31153, 256000) (15701, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (31153, 256000) (15701, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell018 :
    qlt (15701, 128000) (31651, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (15701, 128000) (31651, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell019 :
    qlt (31651, 256000) (319, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (31651, 256000) (319, 2560)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell020 :
    qlt (319, 2560) (32149, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (319, 2560) (32149, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell021 :
    qlt (32149, 256000) (16199, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (32149, 256000) (16199, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell022 :
    qlt (16199, 128000) (32647, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (16199, 128000) (32647, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell023 :
    qlt (32647, 256000) (257, 2000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (32647, 256000) (257, 2000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_002_cell024 :
    qlt (257, 2000) (6629, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (257, 2000) (6629, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_002 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_002_b = true := by
  simp only [q2F_x_002_b, cellsOK, root088_m3_q2F_x_002_cell000.1, root088_m3_q2F_x_002_cell000.2, root088_m3_q2F_x_002_cell001.1, root088_m3_q2F_x_002_cell001.2, root088_m3_q2F_x_002_cell002.1, root088_m3_q2F_x_002_cell002.2, root088_m3_q2F_x_002_cell003.1, root088_m3_q2F_x_002_cell003.2, root088_m3_q2F_x_002_cell004.1, root088_m3_q2F_x_002_cell004.2, root088_m3_q2F_x_002_cell005.1, root088_m3_q2F_x_002_cell005.2, root088_m3_q2F_x_002_cell006.1, root088_m3_q2F_x_002_cell006.2, root088_m3_q2F_x_002_cell007.1, root088_m3_q2F_x_002_cell007.2, root088_m3_q2F_x_002_cell008.1, root088_m3_q2F_x_002_cell008.2, root088_m3_q2F_x_002_cell009.1, root088_m3_q2F_x_002_cell009.2, root088_m3_q2F_x_002_cell010.1, root088_m3_q2F_x_002_cell010.2, root088_m3_q2F_x_002_cell011.1, root088_m3_q2F_x_002_cell011.2, root088_m3_q2F_x_002_cell012.1, root088_m3_q2F_x_002_cell012.2, root088_m3_q2F_x_002_cell013.1, root088_m3_q2F_x_002_cell013.2, root088_m3_q2F_x_002_cell014.1, root088_m3_q2F_x_002_cell014.2, root088_m3_q2F_x_002_cell015.1, root088_m3_q2F_x_002_cell015.2, root088_m3_q2F_x_002_cell016.1, root088_m3_q2F_x_002_cell016.2, root088_m3_q2F_x_002_cell017.1, root088_m3_q2F_x_002_cell017.2, root088_m3_q2F_x_002_cell018.1, root088_m3_q2F_x_002_cell018.2, root088_m3_q2F_x_002_cell019.1, root088_m3_q2F_x_002_cell019.2, root088_m3_q2F_x_002_cell020.1, root088_m3_q2F_x_002_cell020.2, root088_m3_q2F_x_002_cell021.1, root088_m3_q2F_x_002_cell021.2, root088_m3_q2F_x_002_cell022.1, root088_m3_q2F_x_002_cell022.2, root088_m3_q2F_x_002_cell023.1, root088_m3_q2F_x_002_cell023.2, root088_m3_q2F_x_002_cell024.1, root088_m3_q2F_x_002_cell024.2, Bool.true_and]

/-- Breakpoints of cells 75..99 of piece `x` (q = 2). -/
def q2F_x_003_b : List QF := [
  (6629, 51200), (16697, 128000), (33643, 256000), (8473, 64000),
  (34141, 256000), (3439, 25600), (34639, 256000), (4361, 32000),
  (35137, 256000), (17693, 128000), (7127, 51200), (8971, 64000),
  (36133, 256000), (18191, 128000), (36631, 256000), (461, 3200),
  (37129, 256000), (18689, 128000), (37627, 256000), (9469, 64000),
  (305, 2048), (19187, 128000), (38623, 256000), (4859, 32000),
  (39121, 256000), (3937, 25600)]

private theorem root088_m3_q2F_x_003_cell000 :
    qlt (6629, 51200) (16697, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6629, 51200) (16697, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell001 :
    qlt (16697, 128000) (33643, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (16697, 128000) (33643, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell002 :
    qlt (33643, 256000) (8473, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (33643, 256000) (8473, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell003 :
    qlt (8473, 64000) (34141, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8473, 64000) (34141, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell004 :
    qlt (34141, 256000) (3439, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (34141, 256000) (3439, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell005 :
    qlt (3439, 25600) (34639, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3439, 25600) (34639, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell006 :
    qlt (34639, 256000) (4361, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (34639, 256000) (4361, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell007 :
    qlt (4361, 32000) (35137, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4361, 32000) (35137, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell008 :
    qlt (35137, 256000) (17693, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (35137, 256000) (17693, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell009 :
    qlt (17693, 128000) (7127, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17693, 128000) (7127, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell010 :
    qlt (7127, 51200) (8971, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7127, 51200) (8971, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell011 :
    qlt (8971, 64000) (36133, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8971, 64000) (36133, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell012 :
    qlt (36133, 256000) (18191, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (36133, 256000) (18191, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell013 :
    qlt (18191, 128000) (36631, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18191, 128000) (36631, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell014 :
    qlt (36631, 256000) (461, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (36631, 256000) (461, 3200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell015 :
    qlt (461, 3200) (37129, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (461, 3200) (37129, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell016 :
    qlt (37129, 256000) (18689, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (37129, 256000) (18689, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell017 :
    qlt (18689, 128000) (37627, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18689, 128000) (37627, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell018 :
    qlt (37627, 256000) (9469, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (37627, 256000) (9469, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell019 :
    qlt (9469, 64000) (305, 2048) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9469, 64000) (305, 2048)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell020 :
    qlt (305, 2048) (19187, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (305, 2048) (19187, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell021 :
    qlt (19187, 128000) (38623, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19187, 128000) (38623, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell022 :
    qlt (38623, 256000) (4859, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (38623, 256000) (4859, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell023 :
    qlt (4859, 32000) (39121, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4859, 32000) (39121, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_003_cell024 :
    qlt (39121, 256000) (3937, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (39121, 256000) (3937, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_003 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_003_b = true := by
  simp only [q2F_x_003_b, cellsOK, root088_m3_q2F_x_003_cell000.1, root088_m3_q2F_x_003_cell000.2, root088_m3_q2F_x_003_cell001.1, root088_m3_q2F_x_003_cell001.2, root088_m3_q2F_x_003_cell002.1, root088_m3_q2F_x_003_cell002.2, root088_m3_q2F_x_003_cell003.1, root088_m3_q2F_x_003_cell003.2, root088_m3_q2F_x_003_cell004.1, root088_m3_q2F_x_003_cell004.2, root088_m3_q2F_x_003_cell005.1, root088_m3_q2F_x_003_cell005.2, root088_m3_q2F_x_003_cell006.1, root088_m3_q2F_x_003_cell006.2, root088_m3_q2F_x_003_cell007.1, root088_m3_q2F_x_003_cell007.2, root088_m3_q2F_x_003_cell008.1, root088_m3_q2F_x_003_cell008.2, root088_m3_q2F_x_003_cell009.1, root088_m3_q2F_x_003_cell009.2, root088_m3_q2F_x_003_cell010.1, root088_m3_q2F_x_003_cell010.2, root088_m3_q2F_x_003_cell011.1, root088_m3_q2F_x_003_cell011.2, root088_m3_q2F_x_003_cell012.1, root088_m3_q2F_x_003_cell012.2, root088_m3_q2F_x_003_cell013.1, root088_m3_q2F_x_003_cell013.2, root088_m3_q2F_x_003_cell014.1, root088_m3_q2F_x_003_cell014.2, root088_m3_q2F_x_003_cell015.1, root088_m3_q2F_x_003_cell015.2, root088_m3_q2F_x_003_cell016.1, root088_m3_q2F_x_003_cell016.2, root088_m3_q2F_x_003_cell017.1, root088_m3_q2F_x_003_cell017.2, root088_m3_q2F_x_003_cell018.1, root088_m3_q2F_x_003_cell018.2, root088_m3_q2F_x_003_cell019.1, root088_m3_q2F_x_003_cell019.2, root088_m3_q2F_x_003_cell020.1, root088_m3_q2F_x_003_cell020.2, root088_m3_q2F_x_003_cell021.1, root088_m3_q2F_x_003_cell021.2, root088_m3_q2F_x_003_cell022.1, root088_m3_q2F_x_003_cell022.2, root088_m3_q2F_x_003_cell023.1, root088_m3_q2F_x_003_cell023.2, root088_m3_q2F_x_003_cell024.1, root088_m3_q2F_x_003_cell024.2, Bool.true_and]

/-- Breakpoints of cells 100..124 of piece `x` (q = 2). -/
def q2F_x_004_b : List QF := [
  (3937, 25600), (39619, 256000), (9967, 64000), (40117, 256000),
  (20183, 128000), (8123, 51200), (1277, 8000), (41113, 256000),
  (20681, 128000), (41611, 256000), (2093, 12800), (42109, 256000),
  (21179, 128000), (42607, 256000), (5357, 32000), (8621, 51200),
  (21677, 128000), (43603, 256000), (10963, 64000), (44101, 256000),
  (887, 5120), (44599, 256000), (2803, 16000), (45097, 256000),
  (22673, 128000), (9119, 51200)]

private theorem root088_m3_q2F_x_004_cell000 :
    qlt (3937, 25600) (39619, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3937, 25600) (39619, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell001 :
    qlt (39619, 256000) (9967, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (39619, 256000) (9967, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell002 :
    qlt (9967, 64000) (40117, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9967, 64000) (40117, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell003 :
    qlt (40117, 256000) (20183, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (40117, 256000) (20183, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell004 :
    qlt (20183, 128000) (8123, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20183, 128000) (8123, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell005 :
    qlt (8123, 51200) (1277, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8123, 51200) (1277, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell006 :
    qlt (1277, 8000) (41113, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1277, 8000) (41113, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell007 :
    qlt (41113, 256000) (20681, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41113, 256000) (20681, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell008 :
    qlt (20681, 128000) (41611, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20681, 128000) (41611, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell009 :
    qlt (41611, 256000) (2093, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41611, 256000) (2093, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell010 :
    qlt (2093, 12800) (42109, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2093, 12800) (42109, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell011 :
    qlt (42109, 256000) (21179, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (42109, 256000) (21179, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell012 :
    qlt (21179, 128000) (42607, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21179, 128000) (42607, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell013 :
    qlt (42607, 256000) (5357, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (42607, 256000) (5357, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell014 :
    qlt (5357, 32000) (8621, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5357, 32000) (8621, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell015 :
    qlt (8621, 51200) (21677, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8621, 51200) (21677, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell016 :
    qlt (21677, 128000) (43603, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21677, 128000) (43603, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell017 :
    qlt (43603, 256000) (10963, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (43603, 256000) (10963, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell018 :
    qlt (10963, 64000) (44101, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10963, 64000) (44101, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell019 :
    qlt (44101, 256000) (887, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (44101, 256000) (887, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell020 :
    qlt (887, 5120) (44599, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (887, 5120) (44599, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell021 :
    qlt (44599, 256000) (2803, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (44599, 256000) (2803, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell022 :
    qlt (2803, 16000) (45097, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2803, 16000) (45097, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell023 :
    qlt (45097, 256000) (22673, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (45097, 256000) (22673, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_004_cell024 :
    qlt (22673, 128000) (9119, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22673, 128000) (9119, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_004 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_004_b = true := by
  simp only [q2F_x_004_b, cellsOK, root088_m3_q2F_x_004_cell000.1, root088_m3_q2F_x_004_cell000.2, root088_m3_q2F_x_004_cell001.1, root088_m3_q2F_x_004_cell001.2, root088_m3_q2F_x_004_cell002.1, root088_m3_q2F_x_004_cell002.2, root088_m3_q2F_x_004_cell003.1, root088_m3_q2F_x_004_cell003.2, root088_m3_q2F_x_004_cell004.1, root088_m3_q2F_x_004_cell004.2, root088_m3_q2F_x_004_cell005.1, root088_m3_q2F_x_004_cell005.2, root088_m3_q2F_x_004_cell006.1, root088_m3_q2F_x_004_cell006.2, root088_m3_q2F_x_004_cell007.1, root088_m3_q2F_x_004_cell007.2, root088_m3_q2F_x_004_cell008.1, root088_m3_q2F_x_004_cell008.2, root088_m3_q2F_x_004_cell009.1, root088_m3_q2F_x_004_cell009.2, root088_m3_q2F_x_004_cell010.1, root088_m3_q2F_x_004_cell010.2, root088_m3_q2F_x_004_cell011.1, root088_m3_q2F_x_004_cell011.2, root088_m3_q2F_x_004_cell012.1, root088_m3_q2F_x_004_cell012.2, root088_m3_q2F_x_004_cell013.1, root088_m3_q2F_x_004_cell013.2, root088_m3_q2F_x_004_cell014.1, root088_m3_q2F_x_004_cell014.2, root088_m3_q2F_x_004_cell015.1, root088_m3_q2F_x_004_cell015.2, root088_m3_q2F_x_004_cell016.1, root088_m3_q2F_x_004_cell016.2, root088_m3_q2F_x_004_cell017.1, root088_m3_q2F_x_004_cell017.2, root088_m3_q2F_x_004_cell018.1, root088_m3_q2F_x_004_cell018.2, root088_m3_q2F_x_004_cell019.1, root088_m3_q2F_x_004_cell019.2, root088_m3_q2F_x_004_cell020.1, root088_m3_q2F_x_004_cell020.2, root088_m3_q2F_x_004_cell021.1, root088_m3_q2F_x_004_cell021.2, root088_m3_q2F_x_004_cell022.1, root088_m3_q2F_x_004_cell022.2, root088_m3_q2F_x_004_cell023.1, root088_m3_q2F_x_004_cell023.2, root088_m3_q2F_x_004_cell024.1, root088_m3_q2F_x_004_cell024.2, Bool.true_and]

/-- Breakpoints of cells 125..149 of piece `x` (q = 2). -/
def q2F_x_005_b : List QF := [
  (9119, 51200), (11461, 64000), (46093, 256000), (23171, 128000),
  (46591, 256000), (1171, 6400), (47089, 256000), (23669, 128000),
  (47587, 256000), (11959, 64000), (9617, 51200), (24167, 128000),
  (48583, 256000), (763, 4000), (49081, 256000), (4933, 25600),
  (49579, 256000), (12457, 64000), (50077, 256000), (25163, 128000),
  (2023, 10240), (6353, 32000), (51073, 256000), (25661, 128000),
  (51571, 256000), (2591, 12800)]

private theorem root088_m3_q2F_x_005_cell000 :
    qlt (9119, 51200) (11461, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9119, 51200) (11461, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell001 :
    qlt (11461, 64000) (46093, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11461, 64000) (46093, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell002 :
    qlt (46093, 256000) (23171, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (46093, 256000) (23171, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell003 :
    qlt (23171, 128000) (46591, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23171, 128000) (46591, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell004 :
    qlt (46591, 256000) (1171, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (46591, 256000) (1171, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell005 :
    qlt (1171, 6400) (47089, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1171, 6400) (47089, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell006 :
    qlt (47089, 256000) (23669, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (47089, 256000) (23669, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell007 :
    qlt (23669, 128000) (47587, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23669, 128000) (47587, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell008 :
    qlt (47587, 256000) (11959, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (47587, 256000) (11959, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell009 :
    qlt (11959, 64000) (9617, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11959, 64000) (9617, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell010 :
    qlt (9617, 51200) (24167, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9617, 51200) (24167, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell011 :
    qlt (24167, 128000) (48583, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24167, 128000) (48583, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell012 :
    qlt (48583, 256000) (763, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (48583, 256000) (763, 4000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell013 :
    qlt (763, 4000) (49081, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (763, 4000) (49081, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell014 :
    qlt (49081, 256000) (4933, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (49081, 256000) (4933, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell015 :
    qlt (4933, 25600) (49579, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4933, 25600) (49579, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell016 :
    qlt (49579, 256000) (12457, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (49579, 256000) (12457, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell017 :
    qlt (12457, 64000) (50077, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12457, 64000) (50077, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell018 :
    qlt (50077, 256000) (25163, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (50077, 256000) (25163, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell019 :
    qlt (25163, 128000) (2023, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (25163, 128000) (2023, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell020 :
    qlt (2023, 10240) (6353, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2023, 10240) (6353, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell021 :
    qlt (6353, 32000) (51073, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6353, 32000) (51073, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell022 :
    qlt (51073, 256000) (25661, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (51073, 256000) (25661, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell023 :
    qlt (25661, 128000) (51571, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (25661, 128000) (51571, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_005_cell024 :
    qlt (51571, 256000) (2591, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (51571, 256000) (2591, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_005 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_005_b = true := by
  simp only [q2F_x_005_b, cellsOK, root088_m3_q2F_x_005_cell000.1, root088_m3_q2F_x_005_cell000.2, root088_m3_q2F_x_005_cell001.1, root088_m3_q2F_x_005_cell001.2, root088_m3_q2F_x_005_cell002.1, root088_m3_q2F_x_005_cell002.2, root088_m3_q2F_x_005_cell003.1, root088_m3_q2F_x_005_cell003.2, root088_m3_q2F_x_005_cell004.1, root088_m3_q2F_x_005_cell004.2, root088_m3_q2F_x_005_cell005.1, root088_m3_q2F_x_005_cell005.2, root088_m3_q2F_x_005_cell006.1, root088_m3_q2F_x_005_cell006.2, root088_m3_q2F_x_005_cell007.1, root088_m3_q2F_x_005_cell007.2, root088_m3_q2F_x_005_cell008.1, root088_m3_q2F_x_005_cell008.2, root088_m3_q2F_x_005_cell009.1, root088_m3_q2F_x_005_cell009.2, root088_m3_q2F_x_005_cell010.1, root088_m3_q2F_x_005_cell010.2, root088_m3_q2F_x_005_cell011.1, root088_m3_q2F_x_005_cell011.2, root088_m3_q2F_x_005_cell012.1, root088_m3_q2F_x_005_cell012.2, root088_m3_q2F_x_005_cell013.1, root088_m3_q2F_x_005_cell013.2, root088_m3_q2F_x_005_cell014.1, root088_m3_q2F_x_005_cell014.2, root088_m3_q2F_x_005_cell015.1, root088_m3_q2F_x_005_cell015.2, root088_m3_q2F_x_005_cell016.1, root088_m3_q2F_x_005_cell016.2, root088_m3_q2F_x_005_cell017.1, root088_m3_q2F_x_005_cell017.2, root088_m3_q2F_x_005_cell018.1, root088_m3_q2F_x_005_cell018.2, root088_m3_q2F_x_005_cell019.1, root088_m3_q2F_x_005_cell019.2, root088_m3_q2F_x_005_cell020.1, root088_m3_q2F_x_005_cell020.2, root088_m3_q2F_x_005_cell021.1, root088_m3_q2F_x_005_cell021.2, root088_m3_q2F_x_005_cell022.1, root088_m3_q2F_x_005_cell022.2, root088_m3_q2F_x_005_cell023.1, root088_m3_q2F_x_005_cell023.2, root088_m3_q2F_x_005_cell024.1, root088_m3_q2F_x_005_cell024.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
