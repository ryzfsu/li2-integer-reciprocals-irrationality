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

/-- Breakpoints of cells 624..649 of piece `x` (q = 3). -/
def q3F_x_024_b : List QF := [
  (171091, 256000), (8567, 12800), (171589, 256000), (85919, 128000),
  (172087, 256000), (10771, 16000), (34517, 51200), (86417, 128000),
  (173083, 256000), (43333, 64000), (173581, 256000), (17383, 25600),
  (174079, 256000), (21791, 32000), (174577, 256000), (87413, 128000),
  (7003, 10240), (43831, 64000), (175573, 256000), (87911, 128000),
  (176071, 256000), (551, 800), (176569, 256000), (88409, 128000),
  (177067, 256000), (44329, 64000), (35513, 51200)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_024 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_024_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 650..675 of piece `x` (q = 3). -/
def q3F_x_025_b : List QF := [
  (35513, 51200), (88907, 128000), (178063, 256000), (22289, 32000),
  (178561, 256000), (17881, 25600), (179059, 256000), (44827, 64000),
  (179557, 256000), (89903, 128000), (36011, 51200), (11269, 16000),
  (180553, 256000), (90401, 128000), (181051, 256000), (1813, 2560),
  (181549, 256000), (90899, 128000), (182047, 256000), (22787, 32000),
  (36509, 51200), (91397, 128000), (183043, 256000), (45823, 64000),
  (183541, 256000), (18379, 25600), (184039, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_025 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_025_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 676..701 of piece `x` (q = 3). -/
def q3F_x_026_b : List QF := [
  (184039, 256000), (5759, 8000), (184537, 256000), (92393, 128000),
  (37007, 51200), (46321, 64000), (185533, 256000), (92891, 128000),
  (186031, 256000), (4657, 6400), (186529, 256000), (93389, 128000),
  (187027, 256000), (46819, 64000), (7501, 10240), (93887, 128000),
  (188023, 256000), (11767, 16000), (188521, 256000), (18877, 25600),
  (189019, 256000), (47317, 64000), (189517, 256000), (94883, 128000),
  (38003, 51200), (23783, 32000), (190513, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_026 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_026_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 702..727 of piece `x` (q = 3). -/
def q3F_x_027_b : List QF := [
  (190513, 256000), (95381, 128000), (191011, 256000), (9563, 12800),
  (191509, 256000), (95879, 128000), (192007, 256000), (751, 1000),
  (38501, 51200), (96377, 128000), (193003, 256000), (48313, 64000),
  (193501, 256000), (775, 1024), (193999, 256000), (24281, 32000),
  (194497, 256000), (97373, 128000), (38999, 51200), (48811, 64000),
  (195493, 256000), (97871, 128000), (195991, 256000), (2453, 3200),
  (196489, 256000), (98369, 128000), (196987, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_027 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_027_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 728..753 of piece `x` (q = 3). -/
def q3F_x_028_b : List QF := [
  (196987, 256000), (49309, 64000), (39497, 51200), (98867, 128000),
  (197983, 256000), (24779, 32000), (198481, 256000), (19873, 25600),
  (198979, 256000), (49807, 64000), (199477, 256000), (99863, 128000),
  (7999, 10240), (6257, 8000), (200473, 256000), (100361, 128000),
  (200971, 256000), (10061, 12800), (201469, 256000), (100859, 128000),
  (201967, 256000), (25277, 32000), (40493, 51200), (101357, 128000),
  (202963, 256000), (50803, 64000), (203461, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_028 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_028_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 754..779 of piece `x` (q = 3). -/
def q3F_x_029_b : List QF := [
  (203461, 256000), (20371, 25600), (203959, 256000), (12763, 16000),
  (204457, 256000), (102353, 128000), (40991, 51200), (51301, 64000),
  (205453, 256000), (102851, 128000), (205951, 256000), (1031, 1280),
  (206449, 256000), (103349, 128000), (206947, 256000), (51799, 64000),
  (41489, 51200), (103847, 128000), (207943, 256000), (3253, 4000),
  (208441, 256000), (20869, 25600), (208939, 256000), (52297, 64000),
  (209437, 256000), (104843, 128000), (41987, 51200)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q3F_x_029 :
    cellsOK (fieldUB q3D 3 vLogRF .x) (kxQ 3) q3F_x_029_b = true :=
  cellsOK_of_fast (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
