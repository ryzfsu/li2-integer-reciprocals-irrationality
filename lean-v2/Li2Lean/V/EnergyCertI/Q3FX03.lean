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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 468..493 of piece `x` (q = 3). -/
def q3F_x_018_b : List QF := [
  (132247, 256000), (8281, 16000), (26549, 51200), (66497, 128000),
  (133243, 256000), (33373, 64000), (133741, 256000), (13399, 25600),
  (134239, 256000), (16811, 32000), (134737, 256000), (67493, 128000),
  (27047, 51200), (33871, 64000), (135733, 256000), (67991, 128000),
  (136231, 256000), (853, 1600), (136729, 256000), (68489, 128000),
  (137227, 256000), (34369, 64000), (5509, 10240), (68987, 128000),
  (138223, 256000), (17309, 32000), (138721, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_018 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_018_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 494..519 of piece `x` (q = 3). -/
def q3F_x_019_b : List QF := [
  (138721, 256000), (13897, 25600), (139219, 256000), (34867, 64000),
  (139717, 256000), (69983, 128000), (28043, 51200), (8779, 16000),
  (140713, 256000), (70481, 128000), (141211, 256000), (7073, 12800),
  (141709, 256000), (70979, 128000), (142207, 256000), (17807, 32000),
  (28541, 51200), (71477, 128000), (143203, 256000), (35863, 64000),
  (143701, 256000), (2879, 5120), (144199, 256000), (2257, 4000),
  (144697, 256000), (72473, 128000), (29039, 51200)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_019 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_019_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 520..545 of piece `x` (q = 3). -/
def q3F_x_020_b : List QF := [
  (29039, 51200), (36361, 64000), (145693, 256000), (72971, 128000),
  (146191, 256000), (3661, 6400), (146689, 256000), (73469, 128000),
  (147187, 256000), (36859, 64000), (29537, 51200), (73967, 128000),
  (148183, 256000), (9277, 16000), (148681, 256000), (14893, 25600),
  (149179, 256000), (37357, 64000), (149677, 256000), (74963, 128000),
  (6007, 10240), (18803, 32000), (150673, 256000), (75461, 128000),
  (151171, 256000), (7571, 12800), (151669, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_020 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_020_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 546..571 of piece `x` (q = 3). -/
def q3F_x_021_b : List QF := [
  (151669, 256000), (75959, 128000), (152167, 256000), (4763, 8000),
  (30533, 51200), (76457, 128000), (153163, 256000), (38353, 64000),
  (153661, 256000), (15391, 25600), (154159, 256000), (19301, 32000),
  (154657, 256000), (77453, 128000), (31031, 51200), (38851, 64000),
  (155653, 256000), (77951, 128000), (156151, 256000), (391, 640),
  (156649, 256000), (78449, 128000), (157147, 256000), (39349, 64000),
  (31529, 51200), (78947, 128000), (158143, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_021 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_021_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 572..597 of piece `x` (q = 3). -/
def q3F_x_022_b : List QF := [
  (158143, 256000), (19799, 32000), (158641, 256000), (15889, 25600),
  (159139, 256000), (39847, 64000), (159637, 256000), (79943, 128000),
  (32027, 51200), (1253, 2000), (160633, 256000), (80441, 128000),
  (161131, 256000), (8069, 12800), (161629, 256000), (80939, 128000),
  (162127, 256000), (20297, 32000), (1301, 2048), (81437, 128000),
  (163123, 256000), (40843, 64000), (163621, 256000), (16387, 25600),
  (164119, 256000), (10273, 16000), (164617, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_022 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_022_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 598..623 of piece `x` (q = 3). -/
def q3F_x_023_b : List QF := [
  (164617, 256000), (82433, 128000), (33023, 51200), (41341, 64000),
  (165613, 256000), (82931, 128000), (166111, 256000), (4159, 6400),
  (166609, 256000), (83429, 128000), (167107, 256000), (41839, 64000),
  (33521, 51200), (83927, 128000), (168103, 256000), (5261, 8000),
  (168601, 256000), (3377, 5120), (169099, 256000), (42337, 64000),
  (169597, 256000), (84923, 128000), (34019, 51200), (21293, 32000),
  (170593, 256000), (85421, 128000), (171091, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_023 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_023_b = true :=
  cellsOK_of_fast (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
