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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 936..961 of piece `x` (q = 6). -/
def q6F_x_036_b : List QF := [
  (118289, 128000), (94681, 102400), (236827, 256000), (473903, 512000),
  (59269, 64000), (474401, 512000), (9493, 10240), (474899, 512000),
  (118787, 128000), (475397, 512000), (237823, 256000), (95179, 102400),
  (29759, 32000), (476393, 512000), (238321, 256000), (476891, 512000),
  (23857, 25600), (477389, 512000), (238819, 256000), (477887, 512000),
  (59767, 64000), (95677, 102400), (239317, 256000), (478883, 512000),
  (119783, 128000), (479381, 512000), (47963, 51200)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q6F_x_036 :
    cellsOK (fieldUB q6D 6 vLogRF .x) (kxQ 6) q6F_x_036_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 962..987 of piece `x` (q = 6). -/
def q6F_x_037_b : List QF := [
  (47963, 51200), (479879, 512000), (3751, 4000), (480377, 512000),
  (240313, 256000), (3847, 4096), (120281, 128000), (481373, 512000),
  (240811, 256000), (481871, 512000), (12053, 12800), (482369, 512000),
  (241309, 256000), (482867, 512000), (120779, 128000), (96673, 102400),
  (241807, 256000), (483863, 512000), (30257, 32000), (484361, 512000),
  (48461, 51200), (484859, 512000), (121277, 128000), (485357, 512000),
  (242803, 256000), (97171, 102400), (60763, 64000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q6F_x_037 :
    cellsOK (fieldUB q6D 6 vLogRF .x) (kxQ 6) q6F_x_037_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 988..1013 of piece `x` (q = 6). -/
def q6F_x_038_b : List QF := [
  (60763, 64000), (486353, 512000), (243301, 256000), (486851, 512000),
  (4871, 5120), (487349, 512000), (243799, 256000), (487847, 512000),
  (15253, 16000), (97669, 102400), (244297, 256000), (488843, 512000),
  (122273, 128000), (489341, 512000), (48959, 51200), (489839, 512000),
  (61261, 64000), (490337, 512000), (245293, 256000), (98167, 102400),
  (122771, 128000), (491333, 512000), (245791, 256000), (491831, 512000),
  (6151, 6400), (492329, 512000), (246289, 256000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q6F_x_038 :
    cellsOK (fieldUB q6D 6 vLogRF .x) (kxQ 6) q6F_x_038_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 1014..1039 of piece `x` (q = 6). -/
def q6F_x_039_b : List QF := [
  (246289, 256000), (492827, 512000), (123269, 128000), (19733, 20480),
  (246787, 256000), (493823, 512000), (61759, 64000), (494321, 512000),
  (49457, 51200), (494819, 512000), (123767, 128000), (495317, 512000),
  (247783, 256000), (99163, 102400), (7751, 8000), (496313, 512000),
  (248281, 256000), (496811, 512000), (24853, 25600), (497309, 512000),
  (248779, 256000), (497807, 512000), (62257, 64000), (99661, 102400),
  (249277, 256000), (498803, 512000), (124763, 128000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q6F_x_039 :
    cellsOK (fieldUB q6D 6 vLogRF .x) (kxQ 6) q6F_x_039_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 1040..1065 of piece `x` (q = 6). -/
def q6F_x_040_b : List QF := [
  (124763, 128000), (499301, 512000), (9991, 10240), (499799, 512000),
  (31253, 32000), (500297, 512000), (250273, 256000), (100159, 102400),
  (1001839, 1024000), (125261, 128000), (1002337, 1024000), (501293, 512000),
  (200567, 204800), (250771, 256000), (1003333, 1024000), (501791, 512000),
  (1003831, 1024000), (12551, 12800), (1004329, 1024000), (502289, 512000),
  (1004827, 1024000), (251269, 256000), (40213, 40960), (502787, 512000),
  (1005823, 1024000), (125759, 128000), (1006321, 1024000)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q6F_x_040 :
    cellsOK (fieldUB q6D 6 vLogRF .x) (kxQ 6) q6F_x_040_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 1066..1091 of piece `x` (q = 6). -/
def q6F_x_041_b : List QF := [
  (1006321, 1024000), (100657, 102400), (1006819, 1024000), (251767, 256000),
  (1007317, 1024000), (503783, 512000), (201563, 204800), (15751, 16000),
  (1008313, 1024000), (504281, 512000), (1008811, 1024000), (50453, 51200),
  (1009309, 1024000), (504779, 512000), (1009807, 1024000), (126257, 128000),
  (202061, 204800), (505277, 512000), (1010803, 1024000), (252763, 256000),
  (1011301, 1024000), (20231, 20480), (1011799, 1024000), (63253, 64000),
  (1012297, 1024000), (506273, 512000), (202559, 204800)]

/-- 26 cells, about 2392 transcendental evaluations (field mode). -/
theorem q6F_x_041 :
    cellsOK (fieldUB q6D 6 vLogRF .x) (kxQ 6) q6F_x_041_b = true :=
  cellsOK_of_fast (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
