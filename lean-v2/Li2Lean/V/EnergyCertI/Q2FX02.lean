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

/-- Breakpoints of cells 300..324 of piece `x` (q = 2). -/
def q2F_x_012_b : List QF := [
  (8917, 25600), (89419, 256000), (22417, 64000), (89917, 256000),
  (45083, 128000), (18083, 51200), (11333, 32000), (90913, 256000),
  (45581, 128000), (91411, 256000), (4583, 12800), (91909, 256000),
  (46079, 128000), (92407, 256000), (5791, 16000), (18581, 51200),
  (46577, 128000), (93403, 256000), (23413, 64000), (93901, 256000),
  (1883, 5120), (94399, 256000), (11831, 32000), (94897, 256000),
  (47573, 128000), (19079, 51200)]

private theorem root088_m3_q2F_x_012_cell000 :
    qlt (8917, 25600) (89419, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8917, 25600) (89419, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell001 :
    qlt (89419, 256000) (22417, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (89419, 256000) (22417, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell002 :
    qlt (22417, 64000) (89917, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22417, 64000) (89917, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell003 :
    qlt (89917, 256000) (45083, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (89917, 256000) (45083, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell004 :
    qlt (45083, 128000) (18083, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (45083, 128000) (18083, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell005 :
    qlt (18083, 51200) (11333, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18083, 51200) (11333, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell006 :
    qlt (11333, 32000) (90913, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11333, 32000) (90913, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell007 :
    qlt (90913, 256000) (45581, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (90913, 256000) (45581, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell008 :
    qlt (45581, 128000) (91411, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (45581, 128000) (91411, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell009 :
    qlt (91411, 256000) (4583, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (91411, 256000) (4583, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell010 :
    qlt (4583, 12800) (91909, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4583, 12800) (91909, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell011 :
    qlt (91909, 256000) (46079, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (91909, 256000) (46079, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell012 :
    qlt (46079, 128000) (92407, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (46079, 128000) (92407, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell013 :
    qlt (92407, 256000) (5791, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (92407, 256000) (5791, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell014 :
    qlt (5791, 16000) (18581, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5791, 16000) (18581, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell015 :
    qlt (18581, 51200) (46577, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18581, 51200) (46577, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell016 :
    qlt (46577, 128000) (93403, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (46577, 128000) (93403, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell017 :
    qlt (93403, 256000) (23413, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (93403, 256000) (23413, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell018 :
    qlt (23413, 64000) (93901, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23413, 64000) (93901, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell019 :
    qlt (93901, 256000) (1883, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (93901, 256000) (1883, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell020 :
    qlt (1883, 5120) (94399, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1883, 5120) (94399, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell021 :
    qlt (94399, 256000) (11831, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (94399, 256000) (11831, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell022 :
    qlt (11831, 32000) (94897, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11831, 32000) (94897, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell023 :
    qlt (94897, 256000) (47573, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (94897, 256000) (47573, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_012_cell024 :
    qlt (47573, 128000) (19079, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (47573, 128000) (19079, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_012 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_012_b = true := by
  simp only [q2F_x_012_b, cellsOK, root088_m3_q2F_x_012_cell000.1, root088_m3_q2F_x_012_cell000.2, root088_m3_q2F_x_012_cell001.1, root088_m3_q2F_x_012_cell001.2, root088_m3_q2F_x_012_cell002.1, root088_m3_q2F_x_012_cell002.2, root088_m3_q2F_x_012_cell003.1, root088_m3_q2F_x_012_cell003.2, root088_m3_q2F_x_012_cell004.1, root088_m3_q2F_x_012_cell004.2, root088_m3_q2F_x_012_cell005.1, root088_m3_q2F_x_012_cell005.2, root088_m3_q2F_x_012_cell006.1, root088_m3_q2F_x_012_cell006.2, root088_m3_q2F_x_012_cell007.1, root088_m3_q2F_x_012_cell007.2, root088_m3_q2F_x_012_cell008.1, root088_m3_q2F_x_012_cell008.2, root088_m3_q2F_x_012_cell009.1, root088_m3_q2F_x_012_cell009.2, root088_m3_q2F_x_012_cell010.1, root088_m3_q2F_x_012_cell010.2, root088_m3_q2F_x_012_cell011.1, root088_m3_q2F_x_012_cell011.2, root088_m3_q2F_x_012_cell012.1, root088_m3_q2F_x_012_cell012.2, root088_m3_q2F_x_012_cell013.1, root088_m3_q2F_x_012_cell013.2, root088_m3_q2F_x_012_cell014.1, root088_m3_q2F_x_012_cell014.2, root088_m3_q2F_x_012_cell015.1, root088_m3_q2F_x_012_cell015.2, root088_m3_q2F_x_012_cell016.1, root088_m3_q2F_x_012_cell016.2, root088_m3_q2F_x_012_cell017.1, root088_m3_q2F_x_012_cell017.2, root088_m3_q2F_x_012_cell018.1, root088_m3_q2F_x_012_cell018.2, root088_m3_q2F_x_012_cell019.1, root088_m3_q2F_x_012_cell019.2, root088_m3_q2F_x_012_cell020.1, root088_m3_q2F_x_012_cell020.2, root088_m3_q2F_x_012_cell021.1, root088_m3_q2F_x_012_cell021.2, root088_m3_q2F_x_012_cell022.1, root088_m3_q2F_x_012_cell022.2, root088_m3_q2F_x_012_cell023.1, root088_m3_q2F_x_012_cell023.2, root088_m3_q2F_x_012_cell024.1, root088_m3_q2F_x_012_cell024.2, Bool.true_and]

/-- Breakpoints of cells 325..349 of piece `x` (q = 2). -/
def q2F_x_013_b : List QF := [
  (19079, 51200), (23911, 64000), (95893, 256000), (48071, 128000),
  (96391, 256000), (151, 400), (96889, 256000), (48569, 128000),
  (97387, 256000), (24409, 64000), (19577, 51200), (49067, 128000),
  (98383, 256000), (12329, 32000), (98881, 256000), (9913, 25600),
  (99379, 256000), (24907, 64000), (99877, 256000), (50063, 128000),
  (803, 2048), (6289, 16000), (100873, 256000), (50561, 128000),
  (101371, 256000), (5081, 12800)]

private theorem root088_m3_q2F_x_013_cell000 :
    qlt (19079, 51200) (23911, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19079, 51200) (23911, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell001 :
    qlt (23911, 64000) (95893, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23911, 64000) (95893, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell002 :
    qlt (95893, 256000) (48071, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (95893, 256000) (48071, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell003 :
    qlt (48071, 128000) (96391, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (48071, 128000) (96391, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell004 :
    qlt (96391, 256000) (151, 400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (96391, 256000) (151, 400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell005 :
    qlt (151, 400) (96889, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (151, 400) (96889, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell006 :
    qlt (96889, 256000) (48569, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (96889, 256000) (48569, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell007 :
    qlt (48569, 128000) (97387, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (48569, 128000) (97387, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell008 :
    qlt (97387, 256000) (24409, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (97387, 256000) (24409, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell009 :
    qlt (24409, 64000) (19577, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24409, 64000) (19577, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell010 :
    qlt (19577, 51200) (49067, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19577, 51200) (49067, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell011 :
    qlt (49067, 128000) (98383, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (49067, 128000) (98383, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell012 :
    qlt (98383, 256000) (12329, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (98383, 256000) (12329, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell013 :
    qlt (12329, 32000) (98881, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12329, 32000) (98881, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell014 :
    qlt (98881, 256000) (9913, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (98881, 256000) (9913, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell015 :
    qlt (9913, 25600) (99379, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9913, 25600) (99379, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell016 :
    qlt (99379, 256000) (24907, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (99379, 256000) (24907, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell017 :
    qlt (24907, 64000) (99877, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24907, 64000) (99877, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell018 :
    qlt (99877, 256000) (50063, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (99877, 256000) (50063, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell019 :
    qlt (50063, 128000) (803, 2048) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (50063, 128000) (803, 2048)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell020 :
    qlt (803, 2048) (6289, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (803, 2048) (6289, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell021 :
    qlt (6289, 16000) (100873, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6289, 16000) (100873, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell022 :
    qlt (100873, 256000) (50561, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (100873, 256000) (50561, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell023 :
    qlt (50561, 128000) (101371, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (50561, 128000) (101371, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_013_cell024 :
    qlt (101371, 256000) (5081, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (101371, 256000) (5081, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_013 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_013_b = true := by
  simp only [q2F_x_013_b, cellsOK, root088_m3_q2F_x_013_cell000.1, root088_m3_q2F_x_013_cell000.2, root088_m3_q2F_x_013_cell001.1, root088_m3_q2F_x_013_cell001.2, root088_m3_q2F_x_013_cell002.1, root088_m3_q2F_x_013_cell002.2, root088_m3_q2F_x_013_cell003.1, root088_m3_q2F_x_013_cell003.2, root088_m3_q2F_x_013_cell004.1, root088_m3_q2F_x_013_cell004.2, root088_m3_q2F_x_013_cell005.1, root088_m3_q2F_x_013_cell005.2, root088_m3_q2F_x_013_cell006.1, root088_m3_q2F_x_013_cell006.2, root088_m3_q2F_x_013_cell007.1, root088_m3_q2F_x_013_cell007.2, root088_m3_q2F_x_013_cell008.1, root088_m3_q2F_x_013_cell008.2, root088_m3_q2F_x_013_cell009.1, root088_m3_q2F_x_013_cell009.2, root088_m3_q2F_x_013_cell010.1, root088_m3_q2F_x_013_cell010.2, root088_m3_q2F_x_013_cell011.1, root088_m3_q2F_x_013_cell011.2, root088_m3_q2F_x_013_cell012.1, root088_m3_q2F_x_013_cell012.2, root088_m3_q2F_x_013_cell013.1, root088_m3_q2F_x_013_cell013.2, root088_m3_q2F_x_013_cell014.1, root088_m3_q2F_x_013_cell014.2, root088_m3_q2F_x_013_cell015.1, root088_m3_q2F_x_013_cell015.2, root088_m3_q2F_x_013_cell016.1, root088_m3_q2F_x_013_cell016.2, root088_m3_q2F_x_013_cell017.1, root088_m3_q2F_x_013_cell017.2, root088_m3_q2F_x_013_cell018.1, root088_m3_q2F_x_013_cell018.2, root088_m3_q2F_x_013_cell019.1, root088_m3_q2F_x_013_cell019.2, root088_m3_q2F_x_013_cell020.1, root088_m3_q2F_x_013_cell020.2, root088_m3_q2F_x_013_cell021.1, root088_m3_q2F_x_013_cell021.2, root088_m3_q2F_x_013_cell022.1, root088_m3_q2F_x_013_cell022.2, root088_m3_q2F_x_013_cell023.1, root088_m3_q2F_x_013_cell023.2, root088_m3_q2F_x_013_cell024.1, root088_m3_q2F_x_013_cell024.2, Bool.true_and]

/-- Breakpoints of cells 350..374 of piece `x` (q = 2). -/
def q2F_x_014_b : List QF := [
  (5081, 12800), (101869, 256000), (51059, 128000), (102367, 256000),
  (12827, 32000), (20573, 51200), (51557, 128000), (103363, 256000),
  (25903, 64000), (103861, 256000), (10411, 25600), (104359, 256000),
  (3269, 8000), (104857, 256000), (52553, 128000), (21071, 51200),
  (26401, 64000), (105853, 256000), (53051, 128000), (106351, 256000),
  (533, 1280), (106849, 256000), (53549, 128000), (107347, 256000),
  (26899, 64000), (21569, 51200)]

private theorem root088_m3_q2F_x_014_cell000 :
    qlt (5081, 12800) (101869, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5081, 12800) (101869, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell001 :
    qlt (101869, 256000) (51059, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (101869, 256000) (51059, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell002 :
    qlt (51059, 128000) (102367, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (51059, 128000) (102367, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell003 :
    qlt (102367, 256000) (12827, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (102367, 256000) (12827, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell004 :
    qlt (12827, 32000) (20573, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12827, 32000) (20573, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell005 :
    qlt (20573, 51200) (51557, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20573, 51200) (51557, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell006 :
    qlt (51557, 128000) (103363, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (51557, 128000) (103363, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell007 :
    qlt (103363, 256000) (25903, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (103363, 256000) (25903, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell008 :
    qlt (25903, 64000) (103861, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (25903, 64000) (103861, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell009 :
    qlt (103861, 256000) (10411, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (103861, 256000) (10411, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell010 :
    qlt (10411, 25600) (104359, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10411, 25600) (104359, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell011 :
    qlt (104359, 256000) (3269, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (104359, 256000) (3269, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell012 :
    qlt (3269, 8000) (104857, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3269, 8000) (104857, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell013 :
    qlt (104857, 256000) (52553, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (104857, 256000) (52553, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell014 :
    qlt (52553, 128000) (21071, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (52553, 128000) (21071, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell015 :
    qlt (21071, 51200) (26401, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21071, 51200) (26401, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell016 :
    qlt (26401, 64000) (105853, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26401, 64000) (105853, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell017 :
    qlt (105853, 256000) (53051, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (105853, 256000) (53051, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell018 :
    qlt (53051, 128000) (106351, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (53051, 128000) (106351, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell019 :
    qlt (106351, 256000) (533, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (106351, 256000) (533, 1280)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell020 :
    qlt (533, 1280) (106849, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (533, 1280) (106849, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell021 :
    qlt (106849, 256000) (53549, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (106849, 256000) (53549, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell022 :
    qlt (53549, 128000) (107347, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (53549, 128000) (107347, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell023 :
    qlt (107347, 256000) (26899, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (107347, 256000) (26899, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_014_cell024 :
    qlt (26899, 64000) (21569, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26899, 64000) (21569, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_014 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_014_b = true := by
  simp only [q2F_x_014_b, cellsOK, root088_m3_q2F_x_014_cell000.1, root088_m3_q2F_x_014_cell000.2, root088_m3_q2F_x_014_cell001.1, root088_m3_q2F_x_014_cell001.2, root088_m3_q2F_x_014_cell002.1, root088_m3_q2F_x_014_cell002.2, root088_m3_q2F_x_014_cell003.1, root088_m3_q2F_x_014_cell003.2, root088_m3_q2F_x_014_cell004.1, root088_m3_q2F_x_014_cell004.2, root088_m3_q2F_x_014_cell005.1, root088_m3_q2F_x_014_cell005.2, root088_m3_q2F_x_014_cell006.1, root088_m3_q2F_x_014_cell006.2, root088_m3_q2F_x_014_cell007.1, root088_m3_q2F_x_014_cell007.2, root088_m3_q2F_x_014_cell008.1, root088_m3_q2F_x_014_cell008.2, root088_m3_q2F_x_014_cell009.1, root088_m3_q2F_x_014_cell009.2, root088_m3_q2F_x_014_cell010.1, root088_m3_q2F_x_014_cell010.2, root088_m3_q2F_x_014_cell011.1, root088_m3_q2F_x_014_cell011.2, root088_m3_q2F_x_014_cell012.1, root088_m3_q2F_x_014_cell012.2, root088_m3_q2F_x_014_cell013.1, root088_m3_q2F_x_014_cell013.2, root088_m3_q2F_x_014_cell014.1, root088_m3_q2F_x_014_cell014.2, root088_m3_q2F_x_014_cell015.1, root088_m3_q2F_x_014_cell015.2, root088_m3_q2F_x_014_cell016.1, root088_m3_q2F_x_014_cell016.2, root088_m3_q2F_x_014_cell017.1, root088_m3_q2F_x_014_cell017.2, root088_m3_q2F_x_014_cell018.1, root088_m3_q2F_x_014_cell018.2, root088_m3_q2F_x_014_cell019.1, root088_m3_q2F_x_014_cell019.2, root088_m3_q2F_x_014_cell020.1, root088_m3_q2F_x_014_cell020.2, root088_m3_q2F_x_014_cell021.1, root088_m3_q2F_x_014_cell021.2, root088_m3_q2F_x_014_cell022.1, root088_m3_q2F_x_014_cell022.2, root088_m3_q2F_x_014_cell023.1, root088_m3_q2F_x_014_cell023.2, root088_m3_q2F_x_014_cell024.1, root088_m3_q2F_x_014_cell024.2, Bool.true_and]

/-- Breakpoints of cells 375..399 of piece `x` (q = 2). -/
def q2F_x_015_b : List QF := [
  (21569, 51200), (54047, 128000), (108343, 256000), (6787, 16000),
  (108841, 256000), (10909, 25600), (109339, 256000), (27397, 64000),
  (109837, 256000), (55043, 128000), (22067, 51200), (13823, 32000),
  (110833, 256000), (55541, 128000), (111331, 256000), (5579, 12800),
  (111829, 256000), (56039, 128000), (112327, 256000), (1759, 4000),
  (4513, 10240), (56537, 128000), (113323, 256000), (28393, 64000),
  (113821, 256000), (11407, 25600)]

private theorem root088_m3_q2F_x_015_cell000 :
    qlt (21569, 51200) (54047, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21569, 51200) (54047, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell001 :
    qlt (54047, 128000) (108343, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (54047, 128000) (108343, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell002 :
    qlt (108343, 256000) (6787, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (108343, 256000) (6787, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell003 :
    qlt (6787, 16000) (108841, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6787, 16000) (108841, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell004 :
    qlt (108841, 256000) (10909, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (108841, 256000) (10909, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell005 :
    qlt (10909, 25600) (109339, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10909, 25600) (109339, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell006 :
    qlt (109339, 256000) (27397, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (109339, 256000) (27397, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell007 :
    qlt (27397, 64000) (109837, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (27397, 64000) (109837, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell008 :
    qlt (109837, 256000) (55043, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (109837, 256000) (55043, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell009 :
    qlt (55043, 128000) (22067, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (55043, 128000) (22067, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell010 :
    qlt (22067, 51200) (13823, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22067, 51200) (13823, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell011 :
    qlt (13823, 32000) (110833, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13823, 32000) (110833, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell012 :
    qlt (110833, 256000) (55541, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (110833, 256000) (55541, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell013 :
    qlt (55541, 128000) (111331, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (55541, 128000) (111331, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell014 :
    qlt (111331, 256000) (5579, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (111331, 256000) (5579, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell015 :
    qlt (5579, 12800) (111829, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5579, 12800) (111829, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell016 :
    qlt (111829, 256000) (56039, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (111829, 256000) (56039, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell017 :
    qlt (56039, 128000) (112327, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (56039, 128000) (112327, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell018 :
    qlt (112327, 256000) (1759, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (112327, 256000) (1759, 4000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell019 :
    qlt (1759, 4000) (4513, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1759, 4000) (4513, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell020 :
    qlt (4513, 10240) (56537, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4513, 10240) (56537, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell021 :
    qlt (56537, 128000) (113323, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (56537, 128000) (113323, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell022 :
    qlt (113323, 256000) (28393, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (113323, 256000) (28393, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell023 :
    qlt (28393, 64000) (113821, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (28393, 64000) (113821, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_015_cell024 :
    qlt (113821, 256000) (11407, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (113821, 256000) (11407, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_015 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_015_b = true := by
  simp only [q2F_x_015_b, cellsOK, root088_m3_q2F_x_015_cell000.1, root088_m3_q2F_x_015_cell000.2, root088_m3_q2F_x_015_cell001.1, root088_m3_q2F_x_015_cell001.2, root088_m3_q2F_x_015_cell002.1, root088_m3_q2F_x_015_cell002.2, root088_m3_q2F_x_015_cell003.1, root088_m3_q2F_x_015_cell003.2, root088_m3_q2F_x_015_cell004.1, root088_m3_q2F_x_015_cell004.2, root088_m3_q2F_x_015_cell005.1, root088_m3_q2F_x_015_cell005.2, root088_m3_q2F_x_015_cell006.1, root088_m3_q2F_x_015_cell006.2, root088_m3_q2F_x_015_cell007.1, root088_m3_q2F_x_015_cell007.2, root088_m3_q2F_x_015_cell008.1, root088_m3_q2F_x_015_cell008.2, root088_m3_q2F_x_015_cell009.1, root088_m3_q2F_x_015_cell009.2, root088_m3_q2F_x_015_cell010.1, root088_m3_q2F_x_015_cell010.2, root088_m3_q2F_x_015_cell011.1, root088_m3_q2F_x_015_cell011.2, root088_m3_q2F_x_015_cell012.1, root088_m3_q2F_x_015_cell012.2, root088_m3_q2F_x_015_cell013.1, root088_m3_q2F_x_015_cell013.2, root088_m3_q2F_x_015_cell014.1, root088_m3_q2F_x_015_cell014.2, root088_m3_q2F_x_015_cell015.1, root088_m3_q2F_x_015_cell015.2, root088_m3_q2F_x_015_cell016.1, root088_m3_q2F_x_015_cell016.2, root088_m3_q2F_x_015_cell017.1, root088_m3_q2F_x_015_cell017.2, root088_m3_q2F_x_015_cell018.1, root088_m3_q2F_x_015_cell018.2, root088_m3_q2F_x_015_cell019.1, root088_m3_q2F_x_015_cell019.2, root088_m3_q2F_x_015_cell020.1, root088_m3_q2F_x_015_cell020.2, root088_m3_q2F_x_015_cell021.1, root088_m3_q2F_x_015_cell021.2, root088_m3_q2F_x_015_cell022.1, root088_m3_q2F_x_015_cell022.2, root088_m3_q2F_x_015_cell023.1, root088_m3_q2F_x_015_cell023.2, root088_m3_q2F_x_015_cell024.1, root088_m3_q2F_x_015_cell024.2, Bool.true_and]

/-- Breakpoints of cells 400..424 of piece `x` (q = 2). -/
def q2F_x_016_b : List QF := [
  (11407, 25600), (114319, 256000), (14321, 32000), (114817, 256000),
  (57533, 128000), (23063, 51200), (28891, 64000), (115813, 256000),
  (58031, 128000), (116311, 256000), (1457, 3200), (116809, 256000),
  (58529, 128000), (117307, 256000), (29389, 64000), (23561, 51200),
  (59027, 128000), (118303, 256000), (14819, 32000), (118801, 256000),
  (2381, 5120), (119299, 256000), (29887, 64000), (119797, 256000),
  (60023, 128000), (24059, 51200)]

private theorem root088_m3_q2F_x_016_cell000 :
    qlt (11407, 25600) (114319, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11407, 25600) (114319, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell001 :
    qlt (114319, 256000) (14321, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (114319, 256000) (14321, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell002 :
    qlt (14321, 32000) (114817, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (14321, 32000) (114817, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell003 :
    qlt (114817, 256000) (57533, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (114817, 256000) (57533, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell004 :
    qlt (57533, 128000) (23063, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (57533, 128000) (23063, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell005 :
    qlt (23063, 51200) (28891, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23063, 51200) (28891, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell006 :
    qlt (28891, 64000) (115813, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (28891, 64000) (115813, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell007 :
    qlt (115813, 256000) (58031, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (115813, 256000) (58031, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell008 :
    qlt (58031, 128000) (116311, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (58031, 128000) (116311, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell009 :
    qlt (116311, 256000) (1457, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (116311, 256000) (1457, 3200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell010 :
    qlt (1457, 3200) (116809, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1457, 3200) (116809, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell011 :
    qlt (116809, 256000) (58529, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (116809, 256000) (58529, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell012 :
    qlt (58529, 128000) (117307, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (58529, 128000) (117307, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell013 :
    qlt (117307, 256000) (29389, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (117307, 256000) (29389, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell014 :
    qlt (29389, 64000) (23561, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (29389, 64000) (23561, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell015 :
    qlt (23561, 51200) (59027, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23561, 51200) (59027, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell016 :
    qlt (59027, 128000) (118303, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (59027, 128000) (118303, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell017 :
    qlt (118303, 256000) (14819, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (118303, 256000) (14819, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell018 :
    qlt (14819, 32000) (118801, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (14819, 32000) (118801, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell019 :
    qlt (118801, 256000) (2381, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (118801, 256000) (2381, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell020 :
    qlt (2381, 5120) (119299, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2381, 5120) (119299, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell021 :
    qlt (119299, 256000) (29887, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (119299, 256000) (29887, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell022 :
    qlt (29887, 64000) (119797, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (29887, 64000) (119797, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell023 :
    qlt (119797, 256000) (60023, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (119797, 256000) (60023, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_016_cell024 :
    qlt (60023, 128000) (24059, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (60023, 128000) (24059, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_016 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_016_b = true := by
  simp only [q2F_x_016_b, cellsOK, root088_m3_q2F_x_016_cell000.1, root088_m3_q2F_x_016_cell000.2, root088_m3_q2F_x_016_cell001.1, root088_m3_q2F_x_016_cell001.2, root088_m3_q2F_x_016_cell002.1, root088_m3_q2F_x_016_cell002.2, root088_m3_q2F_x_016_cell003.1, root088_m3_q2F_x_016_cell003.2, root088_m3_q2F_x_016_cell004.1, root088_m3_q2F_x_016_cell004.2, root088_m3_q2F_x_016_cell005.1, root088_m3_q2F_x_016_cell005.2, root088_m3_q2F_x_016_cell006.1, root088_m3_q2F_x_016_cell006.2, root088_m3_q2F_x_016_cell007.1, root088_m3_q2F_x_016_cell007.2, root088_m3_q2F_x_016_cell008.1, root088_m3_q2F_x_016_cell008.2, root088_m3_q2F_x_016_cell009.1, root088_m3_q2F_x_016_cell009.2, root088_m3_q2F_x_016_cell010.1, root088_m3_q2F_x_016_cell010.2, root088_m3_q2F_x_016_cell011.1, root088_m3_q2F_x_016_cell011.2, root088_m3_q2F_x_016_cell012.1, root088_m3_q2F_x_016_cell012.2, root088_m3_q2F_x_016_cell013.1, root088_m3_q2F_x_016_cell013.2, root088_m3_q2F_x_016_cell014.1, root088_m3_q2F_x_016_cell014.2, root088_m3_q2F_x_016_cell015.1, root088_m3_q2F_x_016_cell015.2, root088_m3_q2F_x_016_cell016.1, root088_m3_q2F_x_016_cell016.2, root088_m3_q2F_x_016_cell017.1, root088_m3_q2F_x_016_cell017.2, root088_m3_q2F_x_016_cell018.1, root088_m3_q2F_x_016_cell018.2, root088_m3_q2F_x_016_cell019.1, root088_m3_q2F_x_016_cell019.2, root088_m3_q2F_x_016_cell020.1, root088_m3_q2F_x_016_cell020.2, root088_m3_q2F_x_016_cell021.1, root088_m3_q2F_x_016_cell021.2, root088_m3_q2F_x_016_cell022.1, root088_m3_q2F_x_016_cell022.2, root088_m3_q2F_x_016_cell023.1, root088_m3_q2F_x_016_cell023.2, root088_m3_q2F_x_016_cell024.1, root088_m3_q2F_x_016_cell024.2, Bool.true_and]

/-- Breakpoints of cells 425..449 of piece `x` (q = 2). -/
def q2F_x_017_b : List QF := [
  (24059, 51200), (3767, 8000), (120793, 256000), (60521, 128000),
  (121291, 256000), (6077, 12800), (121789, 256000), (61019, 128000),
  (122287, 256000), (15317, 32000), (24557, 51200), (61517, 128000),
  (123283, 256000), (30883, 64000), (123781, 256000), (12403, 25600),
  (124279, 256000), (7783, 16000), (124777, 256000), (62513, 128000),
  (5011, 10240), (31381, 64000), (125773, 256000), (63011, 128000),
  (126271, 256000), (3163, 6400)]

private theorem root088_m3_q2F_x_017_cell000 :
    qlt (24059, 51200) (3767, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24059, 51200) (3767, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell001 :
    qlt (3767, 8000) (120793, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3767, 8000) (120793, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell002 :
    qlt (120793, 256000) (60521, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (120793, 256000) (60521, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell003 :
    qlt (60521, 128000) (121291, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (60521, 128000) (121291, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell004 :
    qlt (121291, 256000) (6077, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (121291, 256000) (6077, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell005 :
    qlt (6077, 12800) (121789, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6077, 12800) (121789, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell006 :
    qlt (121789, 256000) (61019, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (121789, 256000) (61019, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell007 :
    qlt (61019, 128000) (122287, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (61019, 128000) (122287, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell008 :
    qlt (122287, 256000) (15317, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (122287, 256000) (15317, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell009 :
    qlt (15317, 32000) (24557, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (15317, 32000) (24557, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell010 :
    qlt (24557, 51200) (61517, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24557, 51200) (61517, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell011 :
    qlt (61517, 128000) (123283, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (61517, 128000) (123283, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell012 :
    qlt (123283, 256000) (30883, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (123283, 256000) (30883, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell013 :
    qlt (30883, 64000) (123781, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (30883, 64000) (123781, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell014 :
    qlt (123781, 256000) (12403, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (123781, 256000) (12403, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell015 :
    qlt (12403, 25600) (124279, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12403, 25600) (124279, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell016 :
    qlt (124279, 256000) (7783, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (124279, 256000) (7783, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell017 :
    qlt (7783, 16000) (124777, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7783, 16000) (124777, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell018 :
    qlt (124777, 256000) (62513, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (124777, 256000) (62513, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell019 :
    qlt (62513, 128000) (5011, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (62513, 128000) (5011, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell020 :
    qlt (5011, 10240) (31381, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5011, 10240) (31381, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell021 :
    qlt (31381, 64000) (125773, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (31381, 64000) (125773, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell022 :
    qlt (125773, 256000) (63011, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (125773, 256000) (63011, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell023 :
    qlt (63011, 128000) (126271, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (63011, 128000) (126271, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_017_cell024 :
    qlt (126271, 256000) (3163, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (126271, 256000) (3163, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_017 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_017_b = true := by
  simp only [q2F_x_017_b, cellsOK, root088_m3_q2F_x_017_cell000.1, root088_m3_q2F_x_017_cell000.2, root088_m3_q2F_x_017_cell001.1, root088_m3_q2F_x_017_cell001.2, root088_m3_q2F_x_017_cell002.1, root088_m3_q2F_x_017_cell002.2, root088_m3_q2F_x_017_cell003.1, root088_m3_q2F_x_017_cell003.2, root088_m3_q2F_x_017_cell004.1, root088_m3_q2F_x_017_cell004.2, root088_m3_q2F_x_017_cell005.1, root088_m3_q2F_x_017_cell005.2, root088_m3_q2F_x_017_cell006.1, root088_m3_q2F_x_017_cell006.2, root088_m3_q2F_x_017_cell007.1, root088_m3_q2F_x_017_cell007.2, root088_m3_q2F_x_017_cell008.1, root088_m3_q2F_x_017_cell008.2, root088_m3_q2F_x_017_cell009.1, root088_m3_q2F_x_017_cell009.2, root088_m3_q2F_x_017_cell010.1, root088_m3_q2F_x_017_cell010.2, root088_m3_q2F_x_017_cell011.1, root088_m3_q2F_x_017_cell011.2, root088_m3_q2F_x_017_cell012.1, root088_m3_q2F_x_017_cell012.2, root088_m3_q2F_x_017_cell013.1, root088_m3_q2F_x_017_cell013.2, root088_m3_q2F_x_017_cell014.1, root088_m3_q2F_x_017_cell014.2, root088_m3_q2F_x_017_cell015.1, root088_m3_q2F_x_017_cell015.2, root088_m3_q2F_x_017_cell016.1, root088_m3_q2F_x_017_cell016.2, root088_m3_q2F_x_017_cell017.1, root088_m3_q2F_x_017_cell017.2, root088_m3_q2F_x_017_cell018.1, root088_m3_q2F_x_017_cell018.2, root088_m3_q2F_x_017_cell019.1, root088_m3_q2F_x_017_cell019.2, root088_m3_q2F_x_017_cell020.1, root088_m3_q2F_x_017_cell020.2, root088_m3_q2F_x_017_cell021.1, root088_m3_q2F_x_017_cell021.2, root088_m3_q2F_x_017_cell022.1, root088_m3_q2F_x_017_cell022.2, root088_m3_q2F_x_017_cell023.1, root088_m3_q2F_x_017_cell023.2, root088_m3_q2F_x_017_cell024.1, root088_m3_q2F_x_017_cell024.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
