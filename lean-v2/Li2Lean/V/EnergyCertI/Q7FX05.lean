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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 780..805 of piece `x` (q = 7). -/
def q7F_x_030_b : List QF := [
  (26273, 32000), (210433, 256000), (105341, 128000), (210931, 256000),
  (10559, 12800), (211429, 256000), (105839, 128000), (211927, 256000),
  (13261, 16000), (8497, 10240), (106337, 128000), (212923, 256000),
  (53293, 64000), (213421, 256000), (21367, 25600), (213919, 256000),
  (26771, 32000), (214417, 256000), (107333, 128000), (42983, 51200),
  (53791, 64000), (215413, 256000), (107831, 128000), (215911, 256000),
  (1351, 1600), (216409, 256000), (108329, 128000)]

/-- 26 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_x_030 :
    cellsOK (fieldUB q7D 7 vLogRF .x) (kxQ 7) q7F_x_030_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 806..831 of piece `x` (q = 7). -/
def q7F_x_031_b : List QF := [
  (108329, 128000), (216907, 256000), (54289, 64000), (43481, 51200),
  (435059, 512000), (108827, 128000), (435557, 512000), (217903, 256000),
  (27269, 32000), (218401, 256000), (4373, 5120), (218899, 256000),
  (54787, 64000), (219397, 256000), (109823, 128000), (43979, 51200),
  (13759, 16000), (220393, 256000), (110321, 128000), (220891, 256000),
  (442031, 512000), (11057, 12800), (442529, 512000), (221389, 256000),
  (443027, 512000), (110819, 128000), (17741, 20480)]

/-- 26 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_x_031 :
    cellsOK (fieldUB q7D 7 vLogRF .x) (kxQ 7) q7F_x_031_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 832..857 of piece `x` (q = 7). -/
def q7F_x_032_b : List QF := [
  (17741, 20480), (221887, 256000), (444023, 512000), (27767, 32000),
  (444521, 512000), (44477, 51200), (445019, 512000), (111317, 128000),
  (445517, 512000), (222883, 256000), (89203, 102400), (55783, 64000),
  (446513, 512000), (223381, 256000), (447011, 512000), (22363, 25600),
  (447509, 512000), (223879, 256000), (448007, 512000), (1751, 2000),
  (89701, 102400), (224377, 256000), (449003, 512000), (112313, 128000),
  (449501, 512000), (1799, 2048), (449999, 512000)]

/-- 26 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_x_032 :
    cellsOK (fieldUB q7D 7 vLogRF .x) (kxQ 7) q7F_x_032_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 858..883 of piece `x` (q = 7). -/
def q7F_x_033_b : List QF := [
  (449999, 512000), (56281, 64000), (450497, 512000), (225373, 256000),
  (90199, 102400), (112811, 128000), (451493, 512000), (225871, 256000),
  (451991, 512000), (5653, 6400), (452489, 512000), (226369, 256000),
  (452987, 512000), (113309, 128000), (90697, 102400), (226867, 256000),
  (453983, 512000), (56779, 64000), (454481, 512000), (45473, 51200),
  (454979, 512000), (113807, 128000), (455477, 512000), (227863, 256000),
  (18239, 20480), (14257, 16000), (456473, 512000)]

/-- 26 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_x_033 :
    cellsOK (fieldUB q7D 7 vLogRF .x) (kxQ 7) q7F_x_033_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 884..909 of piece `x` (q = 7). -/
def q7F_x_034_b : List QF := [
  (456473, 512000), (228361, 256000), (456971, 512000), (22861, 25600),
  (457469, 512000), (228859, 256000), (457967, 512000), (57277, 64000),
  (91693, 102400), (229357, 256000), (458963, 512000), (114803, 128000),
  (459461, 512000), (45971, 51200), (459959, 512000), (28763, 32000),
  (460457, 512000), (230353, 256000), (92191, 102400), (115301, 128000),
  (461453, 512000), (230851, 256000), (461951, 512000), (2311, 2560),
  (462449, 512000), (231349, 256000), (462947, 512000)]

/-- 26 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_x_034 :
    cellsOK (fieldUB q7D 7 vLogRF .x) (kxQ 7) q7F_x_034_b = true :=
  cellsOK_of_fast (by decide +kernel)

/-- Breakpoints of cells 910..935 of piece `x` (q = 7). -/
def q7F_x_035_b : List QF := [
  (462947, 512000), (115799, 128000), (92689, 102400), (231847, 256000),
  (463943, 512000), (7253, 8000), (464441, 512000), (46469, 51200),
  (464939, 512000), (116297, 128000), (465437, 512000), (232843, 256000),
  (93187, 102400), (58273, 64000), (466433, 512000), (233341, 256000),
  (466931, 512000), (23359, 25600), (467429, 512000), (233839, 256000),
  (467927, 512000), (29261, 32000), (18737, 20480), (234337, 256000),
  (468923, 512000), (117293, 128000), (469421, 512000)]

/-- 26 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_x_035 :
    cellsOK (fieldUB q7D 7 vLogRF .x) (kxQ 7) q7F_x_035_b = true :=
  cellsOK_of_fast (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
