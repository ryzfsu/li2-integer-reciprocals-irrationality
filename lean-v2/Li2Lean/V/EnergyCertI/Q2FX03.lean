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

/-- Breakpoints of cells 450..474 of piece `x` (q = 2). -/
def q2F_x_018_b : List QF := [
  (3163, 6400), (126769, 256000), (63509, 128000), (127267, 256000),
  (31879, 64000), (25553, 51200), (64007, 128000), (128263, 256000),
  (251, 500), (128761, 256000), (12901, 25600), (129259, 256000),
  (32377, 64000), (129757, 256000), (65003, 128000), (26051, 51200),
  (16313, 32000), (130753, 256000), (65501, 128000), (131251, 256000),
  (263, 512), (131749, 256000), (65999, 128000), (132247, 256000),
  (8281, 16000), (26549, 51200)]

private theorem root088_m3_q2F_x_018_cell000 :
    qlt (3163, 6400) (126769, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3163, 6400) (126769, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell001 :
    qlt (126769, 256000) (63509, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (126769, 256000) (63509, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell002 :
    qlt (63509, 128000) (127267, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (63509, 128000) (127267, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell003 :
    qlt (127267, 256000) (31879, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (127267, 256000) (31879, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell004 :
    qlt (31879, 64000) (25553, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (31879, 64000) (25553, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell005 :
    qlt (25553, 51200) (64007, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (25553, 51200) (64007, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell006 :
    qlt (64007, 128000) (128263, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (64007, 128000) (128263, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell007 :
    qlt (128263, 256000) (251, 500) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (128263, 256000) (251, 500)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell008 :
    qlt (251, 500) (128761, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (251, 500) (128761, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell009 :
    qlt (128761, 256000) (12901, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (128761, 256000) (12901, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell010 :
    qlt (12901, 25600) (129259, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (12901, 25600) (129259, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell011 :
    qlt (129259, 256000) (32377, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (129259, 256000) (32377, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell012 :
    qlt (32377, 64000) (129757, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (32377, 64000) (129757, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell013 :
    qlt (129757, 256000) (65003, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (129757, 256000) (65003, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell014 :
    qlt (65003, 128000) (26051, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (65003, 128000) (26051, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell015 :
    qlt (26051, 51200) (16313, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26051, 51200) (16313, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell016 :
    qlt (16313, 32000) (130753, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (16313, 32000) (130753, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell017 :
    qlt (130753, 256000) (65501, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (130753, 256000) (65501, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell018 :
    qlt (65501, 128000) (131251, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (65501, 128000) (131251, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell019 :
    qlt (131251, 256000) (263, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (131251, 256000) (263, 512)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell020 :
    qlt (263, 512) (131749, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (263, 512) (131749, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell021 :
    qlt (131749, 256000) (65999, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (131749, 256000) (65999, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell022 :
    qlt (65999, 128000) (132247, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (65999, 128000) (132247, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell023 :
    qlt (132247, 256000) (8281, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (132247, 256000) (8281, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_018_cell024 :
    qlt (8281, 16000) (26549, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8281, 16000) (26549, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_018 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_018_b = true := by
  simp only [q2F_x_018_b, cellsOK, root088_m3_q2F_x_018_cell000.1, root088_m3_q2F_x_018_cell000.2, root088_m3_q2F_x_018_cell001.1, root088_m3_q2F_x_018_cell001.2, root088_m3_q2F_x_018_cell002.1, root088_m3_q2F_x_018_cell002.2, root088_m3_q2F_x_018_cell003.1, root088_m3_q2F_x_018_cell003.2, root088_m3_q2F_x_018_cell004.1, root088_m3_q2F_x_018_cell004.2, root088_m3_q2F_x_018_cell005.1, root088_m3_q2F_x_018_cell005.2, root088_m3_q2F_x_018_cell006.1, root088_m3_q2F_x_018_cell006.2, root088_m3_q2F_x_018_cell007.1, root088_m3_q2F_x_018_cell007.2, root088_m3_q2F_x_018_cell008.1, root088_m3_q2F_x_018_cell008.2, root088_m3_q2F_x_018_cell009.1, root088_m3_q2F_x_018_cell009.2, root088_m3_q2F_x_018_cell010.1, root088_m3_q2F_x_018_cell010.2, root088_m3_q2F_x_018_cell011.1, root088_m3_q2F_x_018_cell011.2, root088_m3_q2F_x_018_cell012.1, root088_m3_q2F_x_018_cell012.2, root088_m3_q2F_x_018_cell013.1, root088_m3_q2F_x_018_cell013.2, root088_m3_q2F_x_018_cell014.1, root088_m3_q2F_x_018_cell014.2, root088_m3_q2F_x_018_cell015.1, root088_m3_q2F_x_018_cell015.2, root088_m3_q2F_x_018_cell016.1, root088_m3_q2F_x_018_cell016.2, root088_m3_q2F_x_018_cell017.1, root088_m3_q2F_x_018_cell017.2, root088_m3_q2F_x_018_cell018.1, root088_m3_q2F_x_018_cell018.2, root088_m3_q2F_x_018_cell019.1, root088_m3_q2F_x_018_cell019.2, root088_m3_q2F_x_018_cell020.1, root088_m3_q2F_x_018_cell020.2, root088_m3_q2F_x_018_cell021.1, root088_m3_q2F_x_018_cell021.2, root088_m3_q2F_x_018_cell022.1, root088_m3_q2F_x_018_cell022.2, root088_m3_q2F_x_018_cell023.1, root088_m3_q2F_x_018_cell023.2, root088_m3_q2F_x_018_cell024.1, root088_m3_q2F_x_018_cell024.2, Bool.true_and]

/-- Breakpoints of cells 475..499 of piece `x` (q = 2). -/
def q2F_x_019_b : List QF := [
  (26549, 51200), (66497, 128000), (133243, 256000), (33373, 64000),
  (133741, 256000), (13399, 25600), (134239, 256000), (16811, 32000),
  (134737, 256000), (67493, 128000), (27047, 51200), (33871, 64000),
  (135733, 256000), (67991, 128000), (136231, 256000), (853, 1600),
  (136729, 256000), (68489, 128000), (137227, 256000), (34369, 64000),
  (5509, 10240), (68987, 128000), (138223, 256000), (17309, 32000),
  (138721, 256000), (13897, 25600)]

private theorem root088_m3_q2F_x_019_cell000 :
    qlt (26549, 51200) (66497, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (26549, 51200) (66497, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell001 :
    qlt (66497, 128000) (133243, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (66497, 128000) (133243, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell002 :
    qlt (133243, 256000) (33373, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (133243, 256000) (33373, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell003 :
    qlt (33373, 64000) (133741, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (33373, 64000) (133741, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell004 :
    qlt (133741, 256000) (13399, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (133741, 256000) (13399, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell005 :
    qlt (13399, 25600) (134239, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13399, 25600) (134239, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell006 :
    qlt (134239, 256000) (16811, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (134239, 256000) (16811, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell007 :
    qlt (16811, 32000) (134737, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (16811, 32000) (134737, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell008 :
    qlt (134737, 256000) (67493, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (134737, 256000) (67493, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell009 :
    qlt (67493, 128000) (27047, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (67493, 128000) (27047, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell010 :
    qlt (27047, 51200) (33871, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (27047, 51200) (33871, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell011 :
    qlt (33871, 64000) (135733, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (33871, 64000) (135733, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell012 :
    qlt (135733, 256000) (67991, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (135733, 256000) (67991, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell013 :
    qlt (67991, 128000) (136231, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (67991, 128000) (136231, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell014 :
    qlt (136231, 256000) (853, 1600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (136231, 256000) (853, 1600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell015 :
    qlt (853, 1600) (136729, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (853, 1600) (136729, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell016 :
    qlt (136729, 256000) (68489, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (136729, 256000) (68489, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell017 :
    qlt (68489, 128000) (137227, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (68489, 128000) (137227, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell018 :
    qlt (137227, 256000) (34369, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (137227, 256000) (34369, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell019 :
    qlt (34369, 64000) (5509, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (34369, 64000) (5509, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell020 :
    qlt (5509, 10240) (68987, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (5509, 10240) (68987, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell021 :
    qlt (68987, 128000) (138223, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (68987, 128000) (138223, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell022 :
    qlt (138223, 256000) (17309, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (138223, 256000) (17309, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell023 :
    qlt (17309, 32000) (138721, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17309, 32000) (138721, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_019_cell024 :
    qlt (138721, 256000) (13897, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (138721, 256000) (13897, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_019 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_019_b = true := by
  simp only [q2F_x_019_b, cellsOK, root088_m3_q2F_x_019_cell000.1, root088_m3_q2F_x_019_cell000.2, root088_m3_q2F_x_019_cell001.1, root088_m3_q2F_x_019_cell001.2, root088_m3_q2F_x_019_cell002.1, root088_m3_q2F_x_019_cell002.2, root088_m3_q2F_x_019_cell003.1, root088_m3_q2F_x_019_cell003.2, root088_m3_q2F_x_019_cell004.1, root088_m3_q2F_x_019_cell004.2, root088_m3_q2F_x_019_cell005.1, root088_m3_q2F_x_019_cell005.2, root088_m3_q2F_x_019_cell006.1, root088_m3_q2F_x_019_cell006.2, root088_m3_q2F_x_019_cell007.1, root088_m3_q2F_x_019_cell007.2, root088_m3_q2F_x_019_cell008.1, root088_m3_q2F_x_019_cell008.2, root088_m3_q2F_x_019_cell009.1, root088_m3_q2F_x_019_cell009.2, root088_m3_q2F_x_019_cell010.1, root088_m3_q2F_x_019_cell010.2, root088_m3_q2F_x_019_cell011.1, root088_m3_q2F_x_019_cell011.2, root088_m3_q2F_x_019_cell012.1, root088_m3_q2F_x_019_cell012.2, root088_m3_q2F_x_019_cell013.1, root088_m3_q2F_x_019_cell013.2, root088_m3_q2F_x_019_cell014.1, root088_m3_q2F_x_019_cell014.2, root088_m3_q2F_x_019_cell015.1, root088_m3_q2F_x_019_cell015.2, root088_m3_q2F_x_019_cell016.1, root088_m3_q2F_x_019_cell016.2, root088_m3_q2F_x_019_cell017.1, root088_m3_q2F_x_019_cell017.2, root088_m3_q2F_x_019_cell018.1, root088_m3_q2F_x_019_cell018.2, root088_m3_q2F_x_019_cell019.1, root088_m3_q2F_x_019_cell019.2, root088_m3_q2F_x_019_cell020.1, root088_m3_q2F_x_019_cell020.2, root088_m3_q2F_x_019_cell021.1, root088_m3_q2F_x_019_cell021.2, root088_m3_q2F_x_019_cell022.1, root088_m3_q2F_x_019_cell022.2, root088_m3_q2F_x_019_cell023.1, root088_m3_q2F_x_019_cell023.2, root088_m3_q2F_x_019_cell024.1, root088_m3_q2F_x_019_cell024.2, Bool.true_and]

/-- Breakpoints of cells 500..524 of piece `x` (q = 2). -/
def q2F_x_020_b : List QF := [
  (13897, 25600), (139219, 256000), (34867, 64000), (139717, 256000),
  (69983, 128000), (28043, 51200), (8779, 16000), (140713, 256000),
  (70481, 128000), (141211, 256000), (7073, 12800), (141709, 256000),
  (70979, 128000), (142207, 256000), (17807, 32000), (28541, 51200),
  (71477, 128000), (143203, 256000), (35863, 64000), (143701, 256000),
  (2879, 5120), (144199, 256000), (2257, 4000), (144697, 256000),
  (72473, 128000), (29039, 51200)]

private theorem root088_m3_q2F_x_020_cell000 :
    qlt (13897, 25600) (139219, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (13897, 25600) (139219, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell001 :
    qlt (139219, 256000) (34867, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (139219, 256000) (34867, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell002 :
    qlt (34867, 64000) (139717, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (34867, 64000) (139717, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell003 :
    qlt (139717, 256000) (69983, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (139717, 256000) (69983, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell004 :
    qlt (69983, 128000) (28043, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (69983, 128000) (28043, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell005 :
    qlt (28043, 51200) (8779, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (28043, 51200) (8779, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell006 :
    qlt (8779, 16000) (140713, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8779, 16000) (140713, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell007 :
    qlt (140713, 256000) (70481, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (140713, 256000) (70481, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell008 :
    qlt (70481, 128000) (141211, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (70481, 128000) (141211, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell009 :
    qlt (141211, 256000) (7073, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (141211, 256000) (7073, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell010 :
    qlt (7073, 12800) (141709, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7073, 12800) (141709, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell011 :
    qlt (141709, 256000) (70979, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (141709, 256000) (70979, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell012 :
    qlt (70979, 128000) (142207, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (70979, 128000) (142207, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell013 :
    qlt (142207, 256000) (17807, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (142207, 256000) (17807, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell014 :
    qlt (17807, 32000) (28541, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (17807, 32000) (28541, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell015 :
    qlt (28541, 51200) (71477, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (28541, 51200) (71477, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell016 :
    qlt (71477, 128000) (143203, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (71477, 128000) (143203, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell017 :
    qlt (143203, 256000) (35863, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (143203, 256000) (35863, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell018 :
    qlt (35863, 64000) (143701, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (35863, 64000) (143701, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell019 :
    qlt (143701, 256000) (2879, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (143701, 256000) (2879, 5120)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell020 :
    qlt (2879, 5120) (144199, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2879, 5120) (144199, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell021 :
    qlt (144199, 256000) (2257, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (144199, 256000) (2257, 4000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell022 :
    qlt (2257, 4000) (144697, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2257, 4000) (144697, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell023 :
    qlt (144697, 256000) (72473, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (144697, 256000) (72473, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_020_cell024 :
    qlt (72473, 128000) (29039, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (72473, 128000) (29039, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_020 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_020_b = true := by
  simp only [q2F_x_020_b, cellsOK, root088_m3_q2F_x_020_cell000.1, root088_m3_q2F_x_020_cell000.2, root088_m3_q2F_x_020_cell001.1, root088_m3_q2F_x_020_cell001.2, root088_m3_q2F_x_020_cell002.1, root088_m3_q2F_x_020_cell002.2, root088_m3_q2F_x_020_cell003.1, root088_m3_q2F_x_020_cell003.2, root088_m3_q2F_x_020_cell004.1, root088_m3_q2F_x_020_cell004.2, root088_m3_q2F_x_020_cell005.1, root088_m3_q2F_x_020_cell005.2, root088_m3_q2F_x_020_cell006.1, root088_m3_q2F_x_020_cell006.2, root088_m3_q2F_x_020_cell007.1, root088_m3_q2F_x_020_cell007.2, root088_m3_q2F_x_020_cell008.1, root088_m3_q2F_x_020_cell008.2, root088_m3_q2F_x_020_cell009.1, root088_m3_q2F_x_020_cell009.2, root088_m3_q2F_x_020_cell010.1, root088_m3_q2F_x_020_cell010.2, root088_m3_q2F_x_020_cell011.1, root088_m3_q2F_x_020_cell011.2, root088_m3_q2F_x_020_cell012.1, root088_m3_q2F_x_020_cell012.2, root088_m3_q2F_x_020_cell013.1, root088_m3_q2F_x_020_cell013.2, root088_m3_q2F_x_020_cell014.1, root088_m3_q2F_x_020_cell014.2, root088_m3_q2F_x_020_cell015.1, root088_m3_q2F_x_020_cell015.2, root088_m3_q2F_x_020_cell016.1, root088_m3_q2F_x_020_cell016.2, root088_m3_q2F_x_020_cell017.1, root088_m3_q2F_x_020_cell017.2, root088_m3_q2F_x_020_cell018.1, root088_m3_q2F_x_020_cell018.2, root088_m3_q2F_x_020_cell019.1, root088_m3_q2F_x_020_cell019.2, root088_m3_q2F_x_020_cell020.1, root088_m3_q2F_x_020_cell020.2, root088_m3_q2F_x_020_cell021.1, root088_m3_q2F_x_020_cell021.2, root088_m3_q2F_x_020_cell022.1, root088_m3_q2F_x_020_cell022.2, root088_m3_q2F_x_020_cell023.1, root088_m3_q2F_x_020_cell023.2, root088_m3_q2F_x_020_cell024.1, root088_m3_q2F_x_020_cell024.2, Bool.true_and]

/-- Breakpoints of cells 525..549 of piece `x` (q = 2). -/
def q2F_x_021_b : List QF := [
  (29039, 51200), (36361, 64000), (145693, 256000), (72971, 128000),
  (146191, 256000), (3661, 6400), (146689, 256000), (73469, 128000),
  (147187, 256000), (36859, 64000), (29537, 51200), (73967, 128000),
  (148183, 256000), (9277, 16000), (148681, 256000), (14893, 25600),
  (149179, 256000), (37357, 64000), (149677, 256000), (74963, 128000),
  (6007, 10240), (18803, 32000), (150673, 256000), (75461, 128000),
  (151171, 256000), (7571, 12800)]

private theorem root088_m3_q2F_x_021_cell000 :
    qlt (29039, 51200) (36361, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (29039, 51200) (36361, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell001 :
    qlt (36361, 64000) (145693, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (36361, 64000) (145693, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell002 :
    qlt (145693, 256000) (72971, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (145693, 256000) (72971, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell003 :
    qlt (72971, 128000) (146191, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (72971, 128000) (146191, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell004 :
    qlt (146191, 256000) (3661, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (146191, 256000) (3661, 6400)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell005 :
    qlt (3661, 6400) (146689, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (3661, 6400) (146689, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell006 :
    qlt (146689, 256000) (73469, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (146689, 256000) (73469, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell007 :
    qlt (73469, 128000) (147187, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (73469, 128000) (147187, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell008 :
    qlt (147187, 256000) (36859, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (147187, 256000) (36859, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell009 :
    qlt (36859, 64000) (29537, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (36859, 64000) (29537, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell010 :
    qlt (29537, 51200) (73967, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (29537, 51200) (73967, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell011 :
    qlt (73967, 128000) (148183, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (73967, 128000) (148183, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell012 :
    qlt (148183, 256000) (9277, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (148183, 256000) (9277, 16000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell013 :
    qlt (9277, 16000) (148681, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (9277, 16000) (148681, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell014 :
    qlt (148681, 256000) (14893, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (148681, 256000) (14893, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell015 :
    qlt (14893, 25600) (149179, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (14893, 25600) (149179, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell016 :
    qlt (149179, 256000) (37357, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (149179, 256000) (37357, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell017 :
    qlt (37357, 64000) (149677, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (37357, 64000) (149677, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell018 :
    qlt (149677, 256000) (74963, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (149677, 256000) (74963, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell019 :
    qlt (74963, 128000) (6007, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (74963, 128000) (6007, 10240)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell020 :
    qlt (6007, 10240) (18803, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (6007, 10240) (18803, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell021 :
    qlt (18803, 32000) (150673, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (18803, 32000) (150673, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell022 :
    qlt (150673, 256000) (75461, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (150673, 256000) (75461, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell023 :
    qlt (75461, 128000) (151171, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (75461, 128000) (151171, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_021_cell024 :
    qlt (151171, 256000) (7571, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (151171, 256000) (7571, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_021 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_021_b = true := by
  simp only [q2F_x_021_b, cellsOK, root088_m3_q2F_x_021_cell000.1, root088_m3_q2F_x_021_cell000.2, root088_m3_q2F_x_021_cell001.1, root088_m3_q2F_x_021_cell001.2, root088_m3_q2F_x_021_cell002.1, root088_m3_q2F_x_021_cell002.2, root088_m3_q2F_x_021_cell003.1, root088_m3_q2F_x_021_cell003.2, root088_m3_q2F_x_021_cell004.1, root088_m3_q2F_x_021_cell004.2, root088_m3_q2F_x_021_cell005.1, root088_m3_q2F_x_021_cell005.2, root088_m3_q2F_x_021_cell006.1, root088_m3_q2F_x_021_cell006.2, root088_m3_q2F_x_021_cell007.1, root088_m3_q2F_x_021_cell007.2, root088_m3_q2F_x_021_cell008.1, root088_m3_q2F_x_021_cell008.2, root088_m3_q2F_x_021_cell009.1, root088_m3_q2F_x_021_cell009.2, root088_m3_q2F_x_021_cell010.1, root088_m3_q2F_x_021_cell010.2, root088_m3_q2F_x_021_cell011.1, root088_m3_q2F_x_021_cell011.2, root088_m3_q2F_x_021_cell012.1, root088_m3_q2F_x_021_cell012.2, root088_m3_q2F_x_021_cell013.1, root088_m3_q2F_x_021_cell013.2, root088_m3_q2F_x_021_cell014.1, root088_m3_q2F_x_021_cell014.2, root088_m3_q2F_x_021_cell015.1, root088_m3_q2F_x_021_cell015.2, root088_m3_q2F_x_021_cell016.1, root088_m3_q2F_x_021_cell016.2, root088_m3_q2F_x_021_cell017.1, root088_m3_q2F_x_021_cell017.2, root088_m3_q2F_x_021_cell018.1, root088_m3_q2F_x_021_cell018.2, root088_m3_q2F_x_021_cell019.1, root088_m3_q2F_x_021_cell019.2, root088_m3_q2F_x_021_cell020.1, root088_m3_q2F_x_021_cell020.2, root088_m3_q2F_x_021_cell021.1, root088_m3_q2F_x_021_cell021.2, root088_m3_q2F_x_021_cell022.1, root088_m3_q2F_x_021_cell022.2, root088_m3_q2F_x_021_cell023.1, root088_m3_q2F_x_021_cell023.2, root088_m3_q2F_x_021_cell024.1, root088_m3_q2F_x_021_cell024.2, Bool.true_and]

/-- Breakpoints of cells 550..574 of piece `x` (q = 2). -/
def q2F_x_022_b : List QF := [
  (7571, 12800), (151669, 256000), (75959, 128000), (152167, 256000),
  (4763, 8000), (30533, 51200), (76457, 128000), (153163, 256000),
  (38353, 64000), (153661, 256000), (15391, 25600), (154159, 256000),
  (19301, 32000), (154657, 256000), (77453, 128000), (31031, 51200),
  (38851, 64000), (155653, 256000), (77951, 128000), (156151, 256000),
  (391, 640), (156649, 256000), (78449, 128000), (157147, 256000),
  (39349, 64000), (31529, 51200)]

private theorem root088_m3_q2F_x_022_cell000 :
    qlt (7571, 12800) (151669, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (7571, 12800) (151669, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell001 :
    qlt (151669, 256000) (75959, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (151669, 256000) (75959, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell002 :
    qlt (75959, 128000) (152167, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (75959, 128000) (152167, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell003 :
    qlt (152167, 256000) (4763, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (152167, 256000) (4763, 8000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell004 :
    qlt (4763, 8000) (30533, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4763, 8000) (30533, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell005 :
    qlt (30533, 51200) (76457, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (30533, 51200) (76457, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell006 :
    qlt (76457, 128000) (153163, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (76457, 128000) (153163, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell007 :
    qlt (153163, 256000) (38353, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (153163, 256000) (38353, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell008 :
    qlt (38353, 64000) (153661, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (38353, 64000) (153661, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell009 :
    qlt (153661, 256000) (15391, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (153661, 256000) (15391, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell010 :
    qlt (15391, 25600) (154159, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (15391, 25600) (154159, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell011 :
    qlt (154159, 256000) (19301, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (154159, 256000) (19301, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell012 :
    qlt (19301, 32000) (154657, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19301, 32000) (154657, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell013 :
    qlt (154657, 256000) (77453, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (154657, 256000) (77453, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell014 :
    qlt (77453, 128000) (31031, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (77453, 128000) (31031, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell015 :
    qlt (31031, 51200) (38851, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (31031, 51200) (38851, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell016 :
    qlt (38851, 64000) (155653, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (38851, 64000) (155653, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell017 :
    qlt (155653, 256000) (77951, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (155653, 256000) (77951, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell018 :
    qlt (77951, 128000) (156151, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (77951, 128000) (156151, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell019 :
    qlt (156151, 256000) (391, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (156151, 256000) (391, 640)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell020 :
    qlt (391, 640) (156649, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (391, 640) (156649, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell021 :
    qlt (156649, 256000) (78449, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (156649, 256000) (78449, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell022 :
    qlt (78449, 128000) (157147, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (78449, 128000) (157147, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell023 :
    qlt (157147, 256000) (39349, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (157147, 256000) (39349, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_022_cell024 :
    qlt (39349, 64000) (31529, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (39349, 64000) (31529, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_022 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_022_b = true := by
  simp only [q2F_x_022_b, cellsOK, root088_m3_q2F_x_022_cell000.1, root088_m3_q2F_x_022_cell000.2, root088_m3_q2F_x_022_cell001.1, root088_m3_q2F_x_022_cell001.2, root088_m3_q2F_x_022_cell002.1, root088_m3_q2F_x_022_cell002.2, root088_m3_q2F_x_022_cell003.1, root088_m3_q2F_x_022_cell003.2, root088_m3_q2F_x_022_cell004.1, root088_m3_q2F_x_022_cell004.2, root088_m3_q2F_x_022_cell005.1, root088_m3_q2F_x_022_cell005.2, root088_m3_q2F_x_022_cell006.1, root088_m3_q2F_x_022_cell006.2, root088_m3_q2F_x_022_cell007.1, root088_m3_q2F_x_022_cell007.2, root088_m3_q2F_x_022_cell008.1, root088_m3_q2F_x_022_cell008.2, root088_m3_q2F_x_022_cell009.1, root088_m3_q2F_x_022_cell009.2, root088_m3_q2F_x_022_cell010.1, root088_m3_q2F_x_022_cell010.2, root088_m3_q2F_x_022_cell011.1, root088_m3_q2F_x_022_cell011.2, root088_m3_q2F_x_022_cell012.1, root088_m3_q2F_x_022_cell012.2, root088_m3_q2F_x_022_cell013.1, root088_m3_q2F_x_022_cell013.2, root088_m3_q2F_x_022_cell014.1, root088_m3_q2F_x_022_cell014.2, root088_m3_q2F_x_022_cell015.1, root088_m3_q2F_x_022_cell015.2, root088_m3_q2F_x_022_cell016.1, root088_m3_q2F_x_022_cell016.2, root088_m3_q2F_x_022_cell017.1, root088_m3_q2F_x_022_cell017.2, root088_m3_q2F_x_022_cell018.1, root088_m3_q2F_x_022_cell018.2, root088_m3_q2F_x_022_cell019.1, root088_m3_q2F_x_022_cell019.2, root088_m3_q2F_x_022_cell020.1, root088_m3_q2F_x_022_cell020.2, root088_m3_q2F_x_022_cell021.1, root088_m3_q2F_x_022_cell021.2, root088_m3_q2F_x_022_cell022.1, root088_m3_q2F_x_022_cell022.2, root088_m3_q2F_x_022_cell023.1, root088_m3_q2F_x_022_cell023.2, root088_m3_q2F_x_022_cell024.1, root088_m3_q2F_x_022_cell024.2, Bool.true_and]

/-- Breakpoints of cells 575..599 of piece `x` (q = 2). -/
def q2F_x_023_b : List QF := [
  (31529, 51200), (78947, 128000), (158143, 256000), (19799, 32000),
  (158641, 256000), (15889, 25600), (159139, 256000), (39847, 64000),
  (159637, 256000), (79943, 128000), (32027, 51200), (1253, 2000),
  (160633, 256000), (80441, 128000), (161131, 256000), (8069, 12800),
  (161629, 256000), (80939, 128000), (162127, 256000), (20297, 32000),
  (1301, 2048), (81437, 128000), (163123, 256000), (40843, 64000),
  (163621, 256000), (16387, 25600)]

private theorem root088_m3_q2F_x_023_cell000 :
    qlt (31529, 51200) (78947, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (31529, 51200) (78947, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell001 :
    qlt (78947, 128000) (158143, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (78947, 128000) (158143, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell002 :
    qlt (158143, 256000) (19799, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (158143, 256000) (19799, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell003 :
    qlt (19799, 32000) (158641, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (19799, 32000) (158641, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell004 :
    qlt (158641, 256000) (15889, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (158641, 256000) (15889, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell005 :
    qlt (15889, 25600) (159139, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (15889, 25600) (159139, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell006 :
    qlt (159139, 256000) (39847, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (159139, 256000) (39847, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell007 :
    qlt (39847, 64000) (159637, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (39847, 64000) (159637, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell008 :
    qlt (159637, 256000) (79943, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (159637, 256000) (79943, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell009 :
    qlt (79943, 128000) (32027, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (79943, 128000) (32027, 51200)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell010 :
    qlt (32027, 51200) (1253, 2000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (32027, 51200) (1253, 2000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell011 :
    qlt (1253, 2000) (160633, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1253, 2000) (160633, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell012 :
    qlt (160633, 256000) (80441, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (160633, 256000) (80441, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell013 :
    qlt (80441, 128000) (161131, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (80441, 128000) (161131, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell014 :
    qlt (161131, 256000) (8069, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (161131, 256000) (8069, 12800)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell015 :
    qlt (8069, 12800) (161629, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8069, 12800) (161629, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell016 :
    qlt (161629, 256000) (80939, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (161629, 256000) (80939, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell017 :
    qlt (80939, 128000) (162127, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (80939, 128000) (162127, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell018 :
    qlt (162127, 256000) (20297, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (162127, 256000) (20297, 32000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell019 :
    qlt (20297, 32000) (1301, 2048) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (20297, 32000) (1301, 2048)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell020 :
    qlt (1301, 2048) (81437, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1301, 2048) (81437, 128000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell021 :
    qlt (81437, 128000) (163123, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (81437, 128000) (163123, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell022 :
    qlt (163123, 256000) (40843, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (163123, 256000) (40843, 64000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell023 :
    qlt (40843, 64000) (163621, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (40843, 64000) (163621, 256000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_023_cell024 :
    qlt (163621, 256000) (16387, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (163621, 256000) (16387, 25600)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 25 cells, about 2325 transcendental evaluations (field mode). -/
theorem q2F_x_023 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_023_b = true := by
  simp only [q2F_x_023_b, cellsOK, root088_m3_q2F_x_023_cell000.1, root088_m3_q2F_x_023_cell000.2, root088_m3_q2F_x_023_cell001.1, root088_m3_q2F_x_023_cell001.2, root088_m3_q2F_x_023_cell002.1, root088_m3_q2F_x_023_cell002.2, root088_m3_q2F_x_023_cell003.1, root088_m3_q2F_x_023_cell003.2, root088_m3_q2F_x_023_cell004.1, root088_m3_q2F_x_023_cell004.2, root088_m3_q2F_x_023_cell005.1, root088_m3_q2F_x_023_cell005.2, root088_m3_q2F_x_023_cell006.1, root088_m3_q2F_x_023_cell006.2, root088_m3_q2F_x_023_cell007.1, root088_m3_q2F_x_023_cell007.2, root088_m3_q2F_x_023_cell008.1, root088_m3_q2F_x_023_cell008.2, root088_m3_q2F_x_023_cell009.1, root088_m3_q2F_x_023_cell009.2, root088_m3_q2F_x_023_cell010.1, root088_m3_q2F_x_023_cell010.2, root088_m3_q2F_x_023_cell011.1, root088_m3_q2F_x_023_cell011.2, root088_m3_q2F_x_023_cell012.1, root088_m3_q2F_x_023_cell012.2, root088_m3_q2F_x_023_cell013.1, root088_m3_q2F_x_023_cell013.2, root088_m3_q2F_x_023_cell014.1, root088_m3_q2F_x_023_cell014.2, root088_m3_q2F_x_023_cell015.1, root088_m3_q2F_x_023_cell015.2, root088_m3_q2F_x_023_cell016.1, root088_m3_q2F_x_023_cell016.2, root088_m3_q2F_x_023_cell017.1, root088_m3_q2F_x_023_cell017.2, root088_m3_q2F_x_023_cell018.1, root088_m3_q2F_x_023_cell018.2, root088_m3_q2F_x_023_cell019.1, root088_m3_q2F_x_023_cell019.2, root088_m3_q2F_x_023_cell020.1, root088_m3_q2F_x_023_cell020.2, root088_m3_q2F_x_023_cell021.1, root088_m3_q2F_x_023_cell021.2, root088_m3_q2F_x_023_cell022.1, root088_m3_q2F_x_023_cell022.2, root088_m3_q2F_x_023_cell023.1, root088_m3_q2F_x_023_cell023.2, root088_m3_q2F_x_023_cell024.1, root088_m3_q2F_x_023_cell024.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
