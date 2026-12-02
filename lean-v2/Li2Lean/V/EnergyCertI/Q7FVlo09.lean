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

public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R000
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R001
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R002
public import Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R003

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 630..639 of piece `vlo` (q = 7). -/
def q7F_vlo_063_b : List QF := [
  (72181, 128000), (7233, 12800), (72479, 128000), (18157, 32000),
  (72777, 128000), (36463, 64000), (2923, 5120), (9153, 16000),
  (73373, 128000), (36761, 64000), (73671, 128000)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vlo_063 :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) q7F_vlo_063_b = true := by
  simpa only [q7F_vlo_063_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R000.receipt

/-- Breakpoints of cells 640..649 of piece `vlo` (q = 7). -/
def q7F_vlo_064_b : List QF := [
  (73671, 128000), (3691, 6400), (73969, 128000), (37059, 64000),
  (74267, 128000), (4651, 8000), (14913, 25600), (37357, 64000),
  (74863, 128000), (18753, 32000), (75161, 128000)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vlo_064 :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) q7F_vlo_064_b = true := by
  simpa only [q7F_vlo_064_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R001.receipt

/-- Breakpoints of cells 650..659 of piece `vlo` (q = 7). -/
def q7F_vlo_065_b : List QF := [
  (75161, 128000), (7531, 12800), (75459, 128000), (9451, 16000),
  (75757, 128000), (37953, 64000), (15211, 25600), (19051, 32000),
  (76353, 128000), (38251, 64000), (76651, 128000)]

/-- 10 cells, about 2200 transcendental evaluations (field mode). -/
theorem q7F_vlo_065 :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) q7F_vlo_065_b = true := by
  simpa only [q7F_vlo_065_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R002.receipt

/-- Breakpoints of cells 660..660 of piece `vlo` (q = 7). -/
def q7F_vlo_066_b : List QF := [
  (76651, 128000), (3, 5)]

/-- 1 cells, about 220 transcendental evaluations (field mode). -/
theorem q7F_vlo_066 :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) q7F_vlo_066_b = true := by
  simpa only [q7F_vlo_066_b] using Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R003.receipt

end Li2Lean.V.EnergyCertI

end
