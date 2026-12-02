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

/-- Breakpoints of cells 312..337 of piece `x` (q = 3). -/
def q3F_x_012_b : List QF := [
  (93403, 256000), (23413, 64000), (93901, 256000), (1883, 5120),
  (94399, 256000), (11831, 32000), (94897, 256000), (47573, 128000),
  (19079, 51200), (23911, 64000), (95893, 256000), (48071, 128000),
  (96391, 256000), (151, 400), (96889, 256000), (48569, 128000),
  (97387, 256000), (24409, 64000), (19577, 51200), (49067, 128000),
  (98383, 256000), (12329, 32000), (98881, 256000), (9913, 25600),
  (99379, 256000), (24907, 64000), (99877, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_012 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_012_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 338..363 of piece `x` (q = 3). -/
def q3F_x_013_b : List QF := [
  (99877, 256000), (50063, 128000), (803, 2048), (6289, 16000),
  (100873, 256000), (50561, 128000), (101371, 256000), (5081, 12800),
  (101869, 256000), (51059, 128000), (102367, 256000), (12827, 32000),
  (20573, 51200), (51557, 128000), (103363, 256000), (25903, 64000),
  (103861, 256000), (10411, 25600), (104359, 256000), (3269, 8000),
  (104857, 256000), (52553, 128000), (21071, 51200), (26401, 64000),
  (105853, 256000), (53051, 128000), (106351, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_013 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_013_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 364..389 of piece `x` (q = 3). -/
def q3F_x_014_b : List QF := [
  (106351, 256000), (533, 1280), (106849, 256000), (53549, 128000),
  (107347, 256000), (26899, 64000), (21569, 51200), (54047, 128000),
  (108343, 256000), (6787, 16000), (108841, 256000), (10909, 25600),
  (109339, 256000), (27397, 64000), (109837, 256000), (55043, 128000),
  (22067, 51200), (13823, 32000), (110833, 256000), (55541, 128000),
  (111331, 256000), (5579, 12800), (111829, 256000), (56039, 128000),
  (112327, 256000), (1759, 4000), (4513, 10240)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_014 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_014_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 390..415 of piece `x` (q = 3). -/
def q3F_x_015_b : List QF := [
  (4513, 10240), (56537, 128000), (113323, 256000), (28393, 64000),
  (113821, 256000), (11407, 25600), (114319, 256000), (14321, 32000),
  (114817, 256000), (57533, 128000), (23063, 51200), (28891, 64000),
  (115813, 256000), (58031, 128000), (116311, 256000), (1457, 3200),
  (116809, 256000), (58529, 128000), (117307, 256000), (29389, 64000),
  (23561, 51200), (59027, 128000), (118303, 256000), (14819, 32000),
  (118801, 256000), (2381, 5120), (119299, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_015 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_015_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 416..441 of piece `x` (q = 3). -/
def q3F_x_016_b : List QF := [
  (119299, 256000), (29887, 64000), (119797, 256000), (60023, 128000),
  (24059, 51200), (3767, 8000), (120793, 256000), (60521, 128000),
  (121291, 256000), (6077, 12800), (121789, 256000), (61019, 128000),
  (122287, 256000), (15317, 32000), (24557, 51200), (61517, 128000),
  (123283, 256000), (30883, 64000), (123781, 256000), (12403, 25600),
  (124279, 256000), (7783, 16000), (124777, 256000), (62513, 128000),
  (5011, 10240), (31381, 64000), (125773, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_016 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_016_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 442..467 of piece `x` (q = 3). -/
def q3F_x_017_b : List QF := [
  (125773, 256000), (63011, 128000), (126271, 256000), (3163, 6400),
  (126769, 256000), (63509, 128000), (127267, 256000), (31879, 64000),
  (25553, 51200), (64007, 128000), (128263, 256000), (251, 500),
  (128761, 256000), (12901, 25600), (129259, 256000), (32377, 64000),
  (129757, 256000), (65003, 128000), (26051, 51200), (16313, 32000),
  (130753, 256000), (65501, 128000), (131251, 256000), (263, 512),
  (131749, 256000), (65999, 128000), (132247, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_017 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_017_b = true :=
  cellsOK_of_fast (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
