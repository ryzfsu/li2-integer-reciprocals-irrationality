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

/-- Breakpoints of cells 600..624 of piece `x` (q = 2). -/
def q2F_x_024_b : List QF := [
  (16387, 25600), (164119, 256000), (10273, 16000), (164617, 256000),
  (82433, 128000), (33023, 51200), (41341, 64000), (165613, 256000),
  (82931, 128000), (166111, 256000), (4159, 6400), (166609, 256000),
  (83429, 128000), (167107, 256000), (41839, 64000), (33521, 51200),
  (83927, 128000), (168103, 256000), (5261, 8000), (168601, 256000),
  (3377, 5120), (169099, 256000), (42337, 64000), (169597, 256000),
  (84923, 128000), (34019, 51200)]

private theorem root088_m3_q2F_x_024_cell000 :
    qlt (16387, 25600) (164119, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (16387, 25600) (164119, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell001 :
    qlt (164119, 256000) (10273, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (164119, 256000) (10273, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell002 :
    qlt (10273, 16000) (164617, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10273, 16000) (164617, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell003 :
    qlt (164617, 256000) (82433, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (164617, 256000) (82433, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell004 :
    qlt (82433, 128000) (33023, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (82433, 128000) (33023, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell005 :
    qlt (33023, 51200) (41341, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (33023, 51200) (41341, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell006 :
    qlt (41341, 64000) (165613, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41341, 64000) (165613, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell007 :
    qlt (165613, 256000) (82931, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (165613, 256000) (82931, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell008 :
    qlt (82931, 128000) (166111, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (82931, 128000) (166111, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell009 :
    qlt (166111, 256000) (4159, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (166111, 256000) (4159, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell010 :
    qlt (4159, 6400) (166609, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4159, 6400) (166609, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell011 :
    qlt (166609, 256000) (83429, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (166609, 256000) (83429, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell012 :
    qlt (83429, 128000) (167107, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (83429, 128000) (167107, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell013 :
    qlt (167107, 256000) (41839, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (167107, 256000) (41839, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell014 :
    qlt (41839, 64000) (33521, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (41839, 64000) (33521, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell015 :
    qlt (33521, 51200) (83927, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (33521, 51200) (83927, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell016 :
    qlt (83927, 128000) (168103, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (83927, 128000) (168103, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell017 :
    qlt (168103, 256000) (5261, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (168103, 256000) (5261, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell018 :
    qlt (5261, 8000) (168601, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5261, 8000) (168601, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell019 :
    qlt (168601, 256000) (3377, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (168601, 256000) (3377, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell020 :
    qlt (3377, 5120) (169099, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3377, 5120) (169099, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell021 :
    qlt (169099, 256000) (42337, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (169099, 256000) (42337, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell022 :
    qlt (42337, 64000) (169597, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (42337, 64000) (169597, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell023 :
    qlt (169597, 256000) (84923, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (169597, 256000) (84923, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_024_cell024 :
    qlt (84923, 128000) (34019, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (84923, 128000) (34019, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_024 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_024_b = true := by
  simp only [q2F_x_024_b, cellsOK, root088_m3_q2F_x_024_cell000.1, root088_m3_q2F_x_024_cell000.2, root088_m3_q2F_x_024_cell001.1, root088_m3_q2F_x_024_cell001.2, root088_m3_q2F_x_024_cell002.1, root088_m3_q2F_x_024_cell002.2, root088_m3_q2F_x_024_cell003.1, root088_m3_q2F_x_024_cell003.2, root088_m3_q2F_x_024_cell004.1, root088_m3_q2F_x_024_cell004.2, root088_m3_q2F_x_024_cell005.1, root088_m3_q2F_x_024_cell005.2, root088_m3_q2F_x_024_cell006.1, root088_m3_q2F_x_024_cell006.2, root088_m3_q2F_x_024_cell007.1, root088_m3_q2F_x_024_cell007.2, root088_m3_q2F_x_024_cell008.1, root088_m3_q2F_x_024_cell008.2, root088_m3_q2F_x_024_cell009.1, root088_m3_q2F_x_024_cell009.2, root088_m3_q2F_x_024_cell010.1, root088_m3_q2F_x_024_cell010.2, root088_m3_q2F_x_024_cell011.1, root088_m3_q2F_x_024_cell011.2, root088_m3_q2F_x_024_cell012.1, root088_m3_q2F_x_024_cell012.2, root088_m3_q2F_x_024_cell013.1, root088_m3_q2F_x_024_cell013.2, root088_m3_q2F_x_024_cell014.1, root088_m3_q2F_x_024_cell014.2, root088_m3_q2F_x_024_cell015.1, root088_m3_q2F_x_024_cell015.2, root088_m3_q2F_x_024_cell016.1, root088_m3_q2F_x_024_cell016.2, root088_m3_q2F_x_024_cell017.1, root088_m3_q2F_x_024_cell017.2, root088_m3_q2F_x_024_cell018.1, root088_m3_q2F_x_024_cell018.2, root088_m3_q2F_x_024_cell019.1, root088_m3_q2F_x_024_cell019.2, root088_m3_q2F_x_024_cell020.1, root088_m3_q2F_x_024_cell020.2, root088_m3_q2F_x_024_cell021.1, root088_m3_q2F_x_024_cell021.2, root088_m3_q2F_x_024_cell022.1, root088_m3_q2F_x_024_cell022.2, root088_m3_q2F_x_024_cell023.1, root088_m3_q2F_x_024_cell023.2, root088_m3_q2F_x_024_cell024.1, root088_m3_q2F_x_024_cell024.2, Bool.true_and]

/-- Breakpoints of cells 625..649 of piece `x` (q = 2). -/
def q2F_x_025_b : List QF := [
  (34019, 51200), (21293, 32000), (170593, 256000), (85421, 128000),
  (171091, 256000), (8567, 12800), (171589, 256000), (85919, 128000),
  (172087, 256000), (10771, 16000), (34517, 51200), (86417, 128000),
  (173083, 256000), (43333, 64000), (173581, 256000), (17383, 25600),
  (174079, 256000), (21791, 32000), (174577, 256000), (87413, 128000),
  (7003, 10240), (43831, 64000), (175573, 256000), (87911, 128000),
  (176071, 256000), (551, 800)]

private theorem root088_m3_q2F_x_025_cell000 :
    qlt (34019, 51200) (21293, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (34019, 51200) (21293, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell001 :
    qlt (21293, 32000) (170593, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21293, 32000) (170593, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell002 :
    qlt (170593, 256000) (85421, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (170593, 256000) (85421, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell003 :
    qlt (85421, 128000) (171091, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (85421, 128000) (171091, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell004 :
    qlt (171091, 256000) (8567, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (171091, 256000) (8567, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell005 :
    qlt (8567, 12800) (171589, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8567, 12800) (171589, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell006 :
    qlt (171589, 256000) (85919, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (171589, 256000) (85919, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell007 :
    qlt (85919, 128000) (172087, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (85919, 128000) (172087, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell008 :
    qlt (172087, 256000) (10771, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (172087, 256000) (10771, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell009 :
    qlt (10771, 16000) (34517, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (10771, 16000) (34517, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell010 :
    qlt (34517, 51200) (86417, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (34517, 51200) (86417, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell011 :
    qlt (86417, 128000) (173083, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (86417, 128000) (173083, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell012 :
    qlt (173083, 256000) (43333, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (173083, 256000) (43333, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell013 :
    qlt (43333, 64000) (173581, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (43333, 64000) (173581, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell014 :
    qlt (173581, 256000) (17383, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (173581, 256000) (17383, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell015 :
    qlt (17383, 25600) (174079, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17383, 25600) (174079, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell016 :
    qlt (174079, 256000) (21791, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (174079, 256000) (21791, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell017 :
    qlt (21791, 32000) (174577, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (21791, 32000) (174577, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell018 :
    qlt (174577, 256000) (87413, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (174577, 256000) (87413, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell019 :
    qlt (87413, 128000) (7003, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (87413, 128000) (7003, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell020 :
    qlt (7003, 10240) (43831, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7003, 10240) (43831, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell021 :
    qlt (43831, 64000) (175573, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (43831, 64000) (175573, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell022 :
    qlt (175573, 256000) (87911, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (175573, 256000) (87911, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell023 :
    qlt (87911, 128000) (176071, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (87911, 128000) (176071, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_025_cell024 :
    qlt (176071, 256000) (551, 800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (176071, 256000) (551, 800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_025 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_025_b = true := by
  simp only [q2F_x_025_b, cellsOK, root088_m3_q2F_x_025_cell000.1, root088_m3_q2F_x_025_cell000.2, root088_m3_q2F_x_025_cell001.1, root088_m3_q2F_x_025_cell001.2, root088_m3_q2F_x_025_cell002.1, root088_m3_q2F_x_025_cell002.2, root088_m3_q2F_x_025_cell003.1, root088_m3_q2F_x_025_cell003.2, root088_m3_q2F_x_025_cell004.1, root088_m3_q2F_x_025_cell004.2, root088_m3_q2F_x_025_cell005.1, root088_m3_q2F_x_025_cell005.2, root088_m3_q2F_x_025_cell006.1, root088_m3_q2F_x_025_cell006.2, root088_m3_q2F_x_025_cell007.1, root088_m3_q2F_x_025_cell007.2, root088_m3_q2F_x_025_cell008.1, root088_m3_q2F_x_025_cell008.2, root088_m3_q2F_x_025_cell009.1, root088_m3_q2F_x_025_cell009.2, root088_m3_q2F_x_025_cell010.1, root088_m3_q2F_x_025_cell010.2, root088_m3_q2F_x_025_cell011.1, root088_m3_q2F_x_025_cell011.2, root088_m3_q2F_x_025_cell012.1, root088_m3_q2F_x_025_cell012.2, root088_m3_q2F_x_025_cell013.1, root088_m3_q2F_x_025_cell013.2, root088_m3_q2F_x_025_cell014.1, root088_m3_q2F_x_025_cell014.2, root088_m3_q2F_x_025_cell015.1, root088_m3_q2F_x_025_cell015.2, root088_m3_q2F_x_025_cell016.1, root088_m3_q2F_x_025_cell016.2, root088_m3_q2F_x_025_cell017.1, root088_m3_q2F_x_025_cell017.2, root088_m3_q2F_x_025_cell018.1, root088_m3_q2F_x_025_cell018.2, root088_m3_q2F_x_025_cell019.1, root088_m3_q2F_x_025_cell019.2, root088_m3_q2F_x_025_cell020.1, root088_m3_q2F_x_025_cell020.2, root088_m3_q2F_x_025_cell021.1, root088_m3_q2F_x_025_cell021.2, root088_m3_q2F_x_025_cell022.1, root088_m3_q2F_x_025_cell022.2, root088_m3_q2F_x_025_cell023.1, root088_m3_q2F_x_025_cell023.2, root088_m3_q2F_x_025_cell024.1, root088_m3_q2F_x_025_cell024.2, Bool.true_and]

/-- Breakpoints of cells 650..674 of piece `x` (q = 2). -/
def q2F_x_026_b : List QF := [
  (551, 800), (176569, 256000), (88409, 128000), (177067, 256000),
  (44329, 64000), (35513, 51200), (88907, 128000), (178063, 256000),
  (22289, 32000), (178561, 256000), (17881, 25600), (179059, 256000),
  (44827, 64000), (179557, 256000), (89903, 128000), (36011, 51200),
  (11269, 16000), (180553, 256000), (90401, 128000), (181051, 256000),
  (1813, 2560), (181549, 256000), (90899, 128000), (182047, 256000),
  (22787, 32000), (36509, 51200)]

private theorem root088_m3_q2F_x_026_cell000 :
    qlt (551, 800) (176569, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (551, 800) (176569, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell001 :
    qlt (176569, 256000) (88409, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (176569, 256000) (88409, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell002 :
    qlt (88409, 128000) (177067, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (88409, 128000) (177067, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell003 :
    qlt (177067, 256000) (44329, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (177067, 256000) (44329, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell004 :
    qlt (44329, 64000) (35513, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (44329, 64000) (35513, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell005 :
    qlt (35513, 51200) (88907, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (35513, 51200) (88907, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell006 :
    qlt (88907, 128000) (178063, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (88907, 128000) (178063, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell007 :
    qlt (178063, 256000) (22289, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (178063, 256000) (22289, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell008 :
    qlt (22289, 32000) (178561, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22289, 32000) (178561, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell009 :
    qlt (178561, 256000) (17881, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (178561, 256000) (17881, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell010 :
    qlt (17881, 25600) (179059, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17881, 25600) (179059, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell011 :
    qlt (179059, 256000) (44827, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (179059, 256000) (44827, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell012 :
    qlt (44827, 64000) (179557, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (44827, 64000) (179557, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell013 :
    qlt (179557, 256000) (89903, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (179557, 256000) (89903, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell014 :
    qlt (89903, 128000) (36011, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (89903, 128000) (36011, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell015 :
    qlt (36011, 51200) (11269, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (36011, 51200) (11269, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell016 :
    qlt (11269, 16000) (180553, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11269, 16000) (180553, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell017 :
    qlt (180553, 256000) (90401, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (180553, 256000) (90401, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell018 :
    qlt (90401, 128000) (181051, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (90401, 128000) (181051, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell019 :
    qlt (181051, 256000) (1813, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (181051, 256000) (1813, 2560)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell020 :
    qlt (1813, 2560) (181549, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1813, 2560) (181549, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell021 :
    qlt (181549, 256000) (90899, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (181549, 256000) (90899, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell022 :
    qlt (90899, 128000) (182047, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (90899, 128000) (182047, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell023 :
    qlt (182047, 256000) (22787, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (182047, 256000) (22787, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_026_cell024 :
    qlt (22787, 32000) (36509, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (22787, 32000) (36509, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_026 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_026_b = true := by
  simp only [q2F_x_026_b, cellsOK, root088_m3_q2F_x_026_cell000.1, root088_m3_q2F_x_026_cell000.2, root088_m3_q2F_x_026_cell001.1, root088_m3_q2F_x_026_cell001.2, root088_m3_q2F_x_026_cell002.1, root088_m3_q2F_x_026_cell002.2, root088_m3_q2F_x_026_cell003.1, root088_m3_q2F_x_026_cell003.2, root088_m3_q2F_x_026_cell004.1, root088_m3_q2F_x_026_cell004.2, root088_m3_q2F_x_026_cell005.1, root088_m3_q2F_x_026_cell005.2, root088_m3_q2F_x_026_cell006.1, root088_m3_q2F_x_026_cell006.2, root088_m3_q2F_x_026_cell007.1, root088_m3_q2F_x_026_cell007.2, root088_m3_q2F_x_026_cell008.1, root088_m3_q2F_x_026_cell008.2, root088_m3_q2F_x_026_cell009.1, root088_m3_q2F_x_026_cell009.2, root088_m3_q2F_x_026_cell010.1, root088_m3_q2F_x_026_cell010.2, root088_m3_q2F_x_026_cell011.1, root088_m3_q2F_x_026_cell011.2, root088_m3_q2F_x_026_cell012.1, root088_m3_q2F_x_026_cell012.2, root088_m3_q2F_x_026_cell013.1, root088_m3_q2F_x_026_cell013.2, root088_m3_q2F_x_026_cell014.1, root088_m3_q2F_x_026_cell014.2, root088_m3_q2F_x_026_cell015.1, root088_m3_q2F_x_026_cell015.2, root088_m3_q2F_x_026_cell016.1, root088_m3_q2F_x_026_cell016.2, root088_m3_q2F_x_026_cell017.1, root088_m3_q2F_x_026_cell017.2, root088_m3_q2F_x_026_cell018.1, root088_m3_q2F_x_026_cell018.2, root088_m3_q2F_x_026_cell019.1, root088_m3_q2F_x_026_cell019.2, root088_m3_q2F_x_026_cell020.1, root088_m3_q2F_x_026_cell020.2, root088_m3_q2F_x_026_cell021.1, root088_m3_q2F_x_026_cell021.2, root088_m3_q2F_x_026_cell022.1, root088_m3_q2F_x_026_cell022.2, root088_m3_q2F_x_026_cell023.1, root088_m3_q2F_x_026_cell023.2, root088_m3_q2F_x_026_cell024.1, root088_m3_q2F_x_026_cell024.2, Bool.true_and]

/-- Breakpoints of cells 675..699 of piece `x` (q = 2). -/
def q2F_x_027_b : List QF := [
  (36509, 51200), (91397, 128000), (183043, 256000), (45823, 64000),
  (183541, 256000), (18379, 25600), (184039, 256000), (5759, 8000),
  (184537, 256000), (92393, 128000), (37007, 51200), (46321, 64000),
  (185533, 256000), (92891, 128000), (186031, 256000), (4657, 6400),
  (186529, 256000), (93389, 128000), (187027, 256000), (46819, 64000),
  (7501, 10240), (93887, 128000), (188023, 256000), (11767, 16000),
  (188521, 256000), (18877, 25600)]

private theorem root088_m3_q2F_x_027_cell000 :
    qlt (36509, 51200) (91397, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (36509, 51200) (91397, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell001 :
    qlt (91397, 128000) (183043, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (91397, 128000) (183043, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell002 :
    qlt (183043, 256000) (45823, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (183043, 256000) (45823, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell003 :
    qlt (45823, 64000) (183541, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (45823, 64000) (183541, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell004 :
    qlt (183541, 256000) (18379, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (183541, 256000) (18379, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell005 :
    qlt (18379, 25600) (184039, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18379, 25600) (184039, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell006 :
    qlt (184039, 256000) (5759, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (184039, 256000) (5759, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell007 :
    qlt (5759, 8000) (184537, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5759, 8000) (184537, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell008 :
    qlt (184537, 256000) (92393, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (184537, 256000) (92393, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell009 :
    qlt (92393, 128000) (37007, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (92393, 128000) (37007, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell010 :
    qlt (37007, 51200) (46321, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (37007, 51200) (46321, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell011 :
    qlt (46321, 64000) (185533, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (46321, 64000) (185533, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell012 :
    qlt (185533, 256000) (92891, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (185533, 256000) (92891, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell013 :
    qlt (92891, 128000) (186031, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (92891, 128000) (186031, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell014 :
    qlt (186031, 256000) (4657, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (186031, 256000) (4657, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell015 :
    qlt (4657, 6400) (186529, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4657, 6400) (186529, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell016 :
    qlt (186529, 256000) (93389, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (186529, 256000) (93389, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell017 :
    qlt (93389, 128000) (187027, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (93389, 128000) (187027, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell018 :
    qlt (187027, 256000) (46819, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (187027, 256000) (46819, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell019 :
    qlt (46819, 64000) (7501, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (46819, 64000) (7501, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell020 :
    qlt (7501, 10240) (93887, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7501, 10240) (93887, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell021 :
    qlt (93887, 128000) (188023, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (93887, 128000) (188023, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell022 :
    qlt (188023, 256000) (11767, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (188023, 256000) (11767, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell023 :
    qlt (11767, 16000) (188521, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (11767, 16000) (188521, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_027_cell024 :
    qlt (188521, 256000) (18877, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (188521, 256000) (18877, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_027 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_027_b = true := by
  simp only [q2F_x_027_b, cellsOK, root088_m3_q2F_x_027_cell000.1, root088_m3_q2F_x_027_cell000.2, root088_m3_q2F_x_027_cell001.1, root088_m3_q2F_x_027_cell001.2, root088_m3_q2F_x_027_cell002.1, root088_m3_q2F_x_027_cell002.2, root088_m3_q2F_x_027_cell003.1, root088_m3_q2F_x_027_cell003.2, root088_m3_q2F_x_027_cell004.1, root088_m3_q2F_x_027_cell004.2, root088_m3_q2F_x_027_cell005.1, root088_m3_q2F_x_027_cell005.2, root088_m3_q2F_x_027_cell006.1, root088_m3_q2F_x_027_cell006.2, root088_m3_q2F_x_027_cell007.1, root088_m3_q2F_x_027_cell007.2, root088_m3_q2F_x_027_cell008.1, root088_m3_q2F_x_027_cell008.2, root088_m3_q2F_x_027_cell009.1, root088_m3_q2F_x_027_cell009.2, root088_m3_q2F_x_027_cell010.1, root088_m3_q2F_x_027_cell010.2, root088_m3_q2F_x_027_cell011.1, root088_m3_q2F_x_027_cell011.2, root088_m3_q2F_x_027_cell012.1, root088_m3_q2F_x_027_cell012.2, root088_m3_q2F_x_027_cell013.1, root088_m3_q2F_x_027_cell013.2, root088_m3_q2F_x_027_cell014.1, root088_m3_q2F_x_027_cell014.2, root088_m3_q2F_x_027_cell015.1, root088_m3_q2F_x_027_cell015.2, root088_m3_q2F_x_027_cell016.1, root088_m3_q2F_x_027_cell016.2, root088_m3_q2F_x_027_cell017.1, root088_m3_q2F_x_027_cell017.2, root088_m3_q2F_x_027_cell018.1, root088_m3_q2F_x_027_cell018.2, root088_m3_q2F_x_027_cell019.1, root088_m3_q2F_x_027_cell019.2, root088_m3_q2F_x_027_cell020.1, root088_m3_q2F_x_027_cell020.2, root088_m3_q2F_x_027_cell021.1, root088_m3_q2F_x_027_cell021.2, root088_m3_q2F_x_027_cell022.1, root088_m3_q2F_x_027_cell022.2, root088_m3_q2F_x_027_cell023.1, root088_m3_q2F_x_027_cell023.2, root088_m3_q2F_x_027_cell024.1, root088_m3_q2F_x_027_cell024.2, Bool.true_and]

/-- Breakpoints of cells 700..724 of piece `x` (q = 2). -/
def q2F_x_028_b : List QF := [
  (18877, 25600), (189019, 256000), (47317, 64000), (189517, 256000),
  (94883, 128000), (38003, 51200), (23783, 32000), (190513, 256000),
  (95381, 128000), (191011, 256000), (9563, 12800), (191509, 256000),
  (95879, 128000), (192007, 256000), (751, 1000), (38501, 51200),
  (96377, 128000), (193003, 256000), (48313, 64000), (193501, 256000),
  (775, 1024), (193999, 256000), (24281, 32000), (194497, 256000),
  (97373, 128000), (38999, 51200)]

private theorem root088_m3_q2F_x_028_cell000 :
    qlt (18877, 25600) (189019, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18877, 25600) (189019, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell001 :
    qlt (189019, 256000) (47317, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (189019, 256000) (47317, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell002 :
    qlt (47317, 64000) (189517, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (47317, 64000) (189517, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell003 :
    qlt (189517, 256000) (94883, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (189517, 256000) (94883, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell004 :
    qlt (94883, 128000) (38003, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (94883, 128000) (38003, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell005 :
    qlt (38003, 51200) (23783, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (38003, 51200) (23783, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell006 :
    qlt (23783, 32000) (190513, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (23783, 32000) (190513, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell007 :
    qlt (190513, 256000) (95381, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (190513, 256000) (95381, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell008 :
    qlt (95381, 128000) (191011, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (95381, 128000) (191011, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell009 :
    qlt (191011, 256000) (9563, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (191011, 256000) (9563, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell010 :
    qlt (9563, 12800) (191509, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9563, 12800) (191509, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell011 :
    qlt (191509, 256000) (95879, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (191509, 256000) (95879, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell012 :
    qlt (95879, 128000) (192007, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (95879, 128000) (192007, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell013 :
    qlt (192007, 256000) (751, 1000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (192007, 256000) (751, 1000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell014 :
    qlt (751, 1000) (38501, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (751, 1000) (38501, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell015 :
    qlt (38501, 51200) (96377, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (38501, 51200) (96377, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell016 :
    qlt (96377, 128000) (193003, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (96377, 128000) (193003, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell017 :
    qlt (193003, 256000) (48313, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (193003, 256000) (48313, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell018 :
    qlt (48313, 64000) (193501, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (48313, 64000) (193501, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell019 :
    qlt (193501, 256000) (775, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (193501, 256000) (775, 1024)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell020 :
    qlt (775, 1024) (193999, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (775, 1024) (193999, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell021 :
    qlt (193999, 256000) (24281, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (193999, 256000) (24281, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell022 :
    qlt (24281, 32000) (194497, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24281, 32000) (194497, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell023 :
    qlt (194497, 256000) (97373, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (194497, 256000) (97373, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_028_cell024 :
    qlt (97373, 128000) (38999, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (97373, 128000) (38999, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_028 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_028_b = true := by
  simp only [q2F_x_028_b, cellsOK, root088_m3_q2F_x_028_cell000.1, root088_m3_q2F_x_028_cell000.2, root088_m3_q2F_x_028_cell001.1, root088_m3_q2F_x_028_cell001.2, root088_m3_q2F_x_028_cell002.1, root088_m3_q2F_x_028_cell002.2, root088_m3_q2F_x_028_cell003.1, root088_m3_q2F_x_028_cell003.2, root088_m3_q2F_x_028_cell004.1, root088_m3_q2F_x_028_cell004.2, root088_m3_q2F_x_028_cell005.1, root088_m3_q2F_x_028_cell005.2, root088_m3_q2F_x_028_cell006.1, root088_m3_q2F_x_028_cell006.2, root088_m3_q2F_x_028_cell007.1, root088_m3_q2F_x_028_cell007.2, root088_m3_q2F_x_028_cell008.1, root088_m3_q2F_x_028_cell008.2, root088_m3_q2F_x_028_cell009.1, root088_m3_q2F_x_028_cell009.2, root088_m3_q2F_x_028_cell010.1, root088_m3_q2F_x_028_cell010.2, root088_m3_q2F_x_028_cell011.1, root088_m3_q2F_x_028_cell011.2, root088_m3_q2F_x_028_cell012.1, root088_m3_q2F_x_028_cell012.2, root088_m3_q2F_x_028_cell013.1, root088_m3_q2F_x_028_cell013.2, root088_m3_q2F_x_028_cell014.1, root088_m3_q2F_x_028_cell014.2, root088_m3_q2F_x_028_cell015.1, root088_m3_q2F_x_028_cell015.2, root088_m3_q2F_x_028_cell016.1, root088_m3_q2F_x_028_cell016.2, root088_m3_q2F_x_028_cell017.1, root088_m3_q2F_x_028_cell017.2, root088_m3_q2F_x_028_cell018.1, root088_m3_q2F_x_028_cell018.2, root088_m3_q2F_x_028_cell019.1, root088_m3_q2F_x_028_cell019.2, root088_m3_q2F_x_028_cell020.1, root088_m3_q2F_x_028_cell020.2, root088_m3_q2F_x_028_cell021.1, root088_m3_q2F_x_028_cell021.2, root088_m3_q2F_x_028_cell022.1, root088_m3_q2F_x_028_cell022.2, root088_m3_q2F_x_028_cell023.1, root088_m3_q2F_x_028_cell023.2, root088_m3_q2F_x_028_cell024.1, root088_m3_q2F_x_028_cell024.2, Bool.true_and]

/-- Breakpoints of cells 725..749 of piece `x` (q = 2). -/
def q2F_x_029_b : List QF := [
  (38999, 51200), (48811, 64000), (195493, 256000), (97871, 128000),
  (195991, 256000), (2453, 3200), (196489, 256000), (98369, 128000),
  (196987, 256000), (49309, 64000), (39497, 51200), (98867, 128000),
  (197983, 256000), (24779, 32000), (198481, 256000), (19873, 25600),
  (198979, 256000), (49807, 64000), (199477, 256000), (99863, 128000),
  (7999, 10240), (6257, 8000), (200473, 256000), (100361, 128000),
  (200971, 256000), (10061, 12800)]

private theorem root088_m3_q2F_x_029_cell000 :
    qlt (38999, 51200) (48811, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (38999, 51200) (48811, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell001 :
    qlt (48811, 64000) (195493, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (48811, 64000) (195493, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell002 :
    qlt (195493, 256000) (97871, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (195493, 256000) (97871, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell003 :
    qlt (97871, 128000) (195991, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (97871, 128000) (195991, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell004 :
    qlt (195991, 256000) (2453, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (195991, 256000) (2453, 3200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell005 :
    qlt (2453, 3200) (196489, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2453, 3200) (196489, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell006 :
    qlt (196489, 256000) (98369, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (196489, 256000) (98369, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell007 :
    qlt (98369, 128000) (196987, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (98369, 128000) (196987, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell008 :
    qlt (196987, 256000) (49309, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (196987, 256000) (49309, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell009 :
    qlt (49309, 64000) (39497, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (49309, 64000) (39497, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell010 :
    qlt (39497, 51200) (98867, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (39497, 51200) (98867, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell011 :
    qlt (98867, 128000) (197983, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (98867, 128000) (197983, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell012 :
    qlt (197983, 256000) (24779, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (197983, 256000) (24779, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell013 :
    qlt (24779, 32000) (198481, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (24779, 32000) (198481, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell014 :
    qlt (198481, 256000) (19873, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (198481, 256000) (19873, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell015 :
    qlt (19873, 25600) (198979, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19873, 25600) (198979, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell016 :
    qlt (198979, 256000) (49807, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (198979, 256000) (49807, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell017 :
    qlt (49807, 64000) (199477, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (49807, 64000) (199477, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell018 :
    qlt (199477, 256000) (99863, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (199477, 256000) (99863, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell019 :
    qlt (99863, 128000) (7999, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (99863, 128000) (7999, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell020 :
    qlt (7999, 10240) (6257, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7999, 10240) (6257, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell021 :
    qlt (6257, 8000) (200473, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6257, 8000) (200473, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell022 :
    qlt (200473, 256000) (100361, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (200473, 256000) (100361, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell023 :
    qlt (100361, 128000) (200971, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (100361, 128000) (200971, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_029_cell024 :
    qlt (200971, 256000) (10061, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (200971, 256000) (10061, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_029 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_029_b = true := by
  simp only [q2F_x_029_b, cellsOK, root088_m3_q2F_x_029_cell000.1, root088_m3_q2F_x_029_cell000.2, root088_m3_q2F_x_029_cell001.1, root088_m3_q2F_x_029_cell001.2, root088_m3_q2F_x_029_cell002.1, root088_m3_q2F_x_029_cell002.2, root088_m3_q2F_x_029_cell003.1, root088_m3_q2F_x_029_cell003.2, root088_m3_q2F_x_029_cell004.1, root088_m3_q2F_x_029_cell004.2, root088_m3_q2F_x_029_cell005.1, root088_m3_q2F_x_029_cell005.2, root088_m3_q2F_x_029_cell006.1, root088_m3_q2F_x_029_cell006.2, root088_m3_q2F_x_029_cell007.1, root088_m3_q2F_x_029_cell007.2, root088_m3_q2F_x_029_cell008.1, root088_m3_q2F_x_029_cell008.2, root088_m3_q2F_x_029_cell009.1, root088_m3_q2F_x_029_cell009.2, root088_m3_q2F_x_029_cell010.1, root088_m3_q2F_x_029_cell010.2, root088_m3_q2F_x_029_cell011.1, root088_m3_q2F_x_029_cell011.2, root088_m3_q2F_x_029_cell012.1, root088_m3_q2F_x_029_cell012.2, root088_m3_q2F_x_029_cell013.1, root088_m3_q2F_x_029_cell013.2, root088_m3_q2F_x_029_cell014.1, root088_m3_q2F_x_029_cell014.2, root088_m3_q2F_x_029_cell015.1, root088_m3_q2F_x_029_cell015.2, root088_m3_q2F_x_029_cell016.1, root088_m3_q2F_x_029_cell016.2, root088_m3_q2F_x_029_cell017.1, root088_m3_q2F_x_029_cell017.2, root088_m3_q2F_x_029_cell018.1, root088_m3_q2F_x_029_cell018.2, root088_m3_q2F_x_029_cell019.1, root088_m3_q2F_x_029_cell019.2, root088_m3_q2F_x_029_cell020.1, root088_m3_q2F_x_029_cell020.2, root088_m3_q2F_x_029_cell021.1, root088_m3_q2F_x_029_cell021.2, root088_m3_q2F_x_029_cell022.1, root088_m3_q2F_x_029_cell022.2, root088_m3_q2F_x_029_cell023.1, root088_m3_q2F_x_029_cell023.2, root088_m3_q2F_x_029_cell024.1, root088_m3_q2F_x_029_cell024.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
