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

/-- Breakpoints of cells 156..181 of piece `x` (q = 3). -/
def q3F_x_006_b : List QF := [
  (54559, 256000), (6851, 32000), (55057, 256000), (27653, 128000),
  (11111, 51200), (13951, 64000), (56053, 256000), (28151, 128000),
  (56551, 256000), (71, 320), (57049, 256000), (28649, 128000),
  (57547, 256000), (14449, 64000), (11609, 51200), (29147, 128000),
  (58543, 256000), (7349, 32000), (59041, 256000), (5929, 25600),
  (59539, 256000), (14947, 64000), (60037, 256000), (30143, 128000),
  (12107, 51200), (3799, 16000), (61033, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_006 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_006_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 182..207 of piece `x` (q = 3). -/
def q3F_x_007_b : List QF := [
  (61033, 256000), (30641, 128000), (61531, 256000), (3089, 12800),
  (62029, 256000), (31139, 128000), (62527, 256000), (7847, 32000),
  (2521, 10240), (31637, 128000), (63523, 256000), (15943, 64000),
  (64021, 256000), (6427, 25600), (64519, 256000), (253, 1000),
  (65017, 256000), (32633, 128000), (13103, 51200), (16441, 64000),
  (66013, 256000), (33131, 128000), (66511, 256000), (1669, 6400),
  (67009, 256000), (33629, 128000), (67507, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_007 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_007_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 208..233 of piece `x` (q = 3). -/
def q3F_x_008_b : List QF := [
  (67507, 256000), (16939, 64000), (13601, 51200), (34127, 128000),
  (68503, 256000), (4297, 16000), (69001, 256000), (277, 1024),
  (69499, 256000), (17437, 64000), (69997, 256000), (35123, 128000),
  (14099, 51200), (8843, 32000), (70993, 256000), (35621, 128000),
  (71491, 256000), (3587, 12800), (71989, 256000), (36119, 128000),
  (72487, 256000), (2273, 8000), (14597, 51200), (36617, 128000),
  (73483, 256000), (18433, 64000), (73981, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_008 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_008_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 234..259 of piece `x` (q = 3). -/
def q3F_x_009_b : List QF := [
  (73981, 256000), (7423, 25600), (74479, 256000), (9341, 32000),
  (74977, 256000), (37613, 128000), (3019, 10240), (18931, 64000),
  (75973, 256000), (38111, 128000), (76471, 256000), (959, 3200),
  (76969, 256000), (38609, 128000), (77467, 256000), (19429, 64000),
  (15593, 51200), (39107, 128000), (78463, 256000), (9839, 32000),
  (78961, 256000), (7921, 25600), (79459, 256000), (19927, 64000),
  (79957, 256000), (40103, 128000), (16091, 51200)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_009 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_009_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 260..285 of piece `x` (q = 3). -/
def q3F_x_010_b : List QF := [
  (16091, 51200), (1261, 4000), (80953, 256000), (40601, 128000),
  (81451, 256000), (817, 2560), (81949, 256000), (41099, 128000),
  (82447, 256000), (10337, 32000), (16589, 51200), (41597, 128000),
  (83443, 256000), (20923, 64000), (83941, 256000), (8419, 25600),
  (84439, 256000), (5293, 16000), (84937, 256000), (42593, 128000),
  (17087, 51200), (21421, 64000), (85933, 256000), (43091, 128000),
  (86431, 256000), (2167, 6400), (86929, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_010 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_010_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 286..311 of piece `x` (q = 3). -/
def q3F_x_011_b : List QF := [
  (86929, 256000), (43589, 128000), (87427, 256000), (21919, 64000),
  (3517, 10240), (44087, 128000), (88423, 256000), (2771, 8000),
  (88921, 256000), (8917, 25600), (89419, 256000), (22417, 64000),
  (89917, 256000), (45083, 128000), (18083, 51200), (11333, 32000),
  (90913, 256000), (45581, 128000), (91411, 256000), (4583, 12800),
  (91909, 256000), (46079, 128000), (92407, 256000), (5791, 16000),
  (18581, 51200), (46577, 128000), (93403, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_011 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_011_b = true :=
  cellsOK_of_fast (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
