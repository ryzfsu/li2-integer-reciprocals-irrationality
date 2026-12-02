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

public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R003
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R004
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R005

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 630..639 of piece `vhi` (q = 7). -/
def q7F_vhi_063_b : List QF := [
  (5091, 5120), (1273, 1280), (5093, 5120), (2547, 2560),
  (1019, 1024), (637, 640), (5097, 5120), (2549, 2560),
  (5099, 5120), (255, 256), (5101, 5120)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vhi_063 :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) q7F_vhi_063_b = true := by
  simpa only [q7F_vhi_063_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R000.receipt

/-- Breakpoints of cells 640..649 of piece `vhi` (q = 7). -/
def q7F_vhi_064_b : List QF := [
  (5101, 5120), (2551, 2560), (5103, 5120), (319, 320),
  (1021, 1024), (2553, 2560), (5107, 5120), (2043, 2048),
  (1277, 1280), (10217, 10240), (5109, 5120)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vhi_064 :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) q7F_vhi_064_b = true := by
  simpa only [q7F_vhi_064_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R001.receipt

/-- Breakpoints of cells 650..659 of piece `vhi` (q = 7). -/
def q7F_vhi_065_b : List QF := [
  (5109, 5120), (10219, 10240), (511, 512), (10221, 10240),
  (5111, 5120), (10223, 10240), (20447, 20480), (639, 640),
  (20449, 20480), (2045, 2048), (20451, 20480)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vhi_065 :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) q7F_vhi_065_b = true := by
  simpa only [q7F_vhi_065_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R002.receipt

/-- Breakpoints of cells 660..669 of piece `vhi` (q = 7). -/
def q7F_vhi_066_b : List QF := [
  (20451, 20480), (5113, 5120), (20453, 20480), (10227, 10240),
  (4091, 4096), (2557, 2560), (10229, 10240), (1023, 1024),
  (10231, 10240), (1279, 1280), (10233, 10240)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vhi_066 :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) q7F_vhi_066_b = true := by
  simpa only [q7F_vhi_066_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R003.receipt

/-- Breakpoints of cells 670..679 of piece `vhi` (q = 7). -/
def q7F_vhi_067_b : List QF := [
  (10233, 10240), (5117, 5120), (2047, 2048), (20471, 20480),
  (2559, 2560), (20473, 20480), (10237, 10240), (4095, 4096),
  (5119, 5120), (20477, 20480), (10239, 10240)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vhi_067 :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) q7F_vhi_067_b = true := by
  simpa only [q7F_vhi_067_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R004.receipt

/-- Breakpoints of cells 680..682 of piece `vhi` (q = 7). -/
def q7F_vhi_068_b : List QF := [
  (10239, 10240), (20479, 20480), (40959, 40960), (1, 1)]

/-- 3 cells, about 660 transcendental evaluations (field mode). -/
theorem q7F_vhi_068 :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) q7F_vhi_068_b = true := by
  simpa only [q7F_vhi_068_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R005.receipt

end Li2Lean.V.EnergyCertI

end
