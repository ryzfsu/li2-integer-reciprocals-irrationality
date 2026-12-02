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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R003

open IK

private theorem root088_m3_q7F_vhi_066_cell000 :
    qlt (20451, 20480) (5113, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (20451, 20480) (5113, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell001 :
    qlt (5113, 5120) (20453, 20480) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5113, 5120) (20453, 20480)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell002 :
    qlt (20453, 20480) (10227, 10240) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (20453, 20480) (10227, 10240)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell003 :
    qlt (10227, 10240) (4091, 4096) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (10227, 10240) (4091, 4096)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell004 :
    qlt (4091, 4096) (2557, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (4091, 4096) (2557, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell005 :
    qlt (2557, 2560) (10229, 10240) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2557, 2560) (10229, 10240)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell006 :
    qlt (10229, 10240) (1023, 1024) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (10229, 10240) (1023, 1024)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell007 :
    qlt (1023, 1024) (10231, 10240) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1023, 1024) (10231, 10240)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell008 :
    qlt (10231, 10240) (1279, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (10231, 10240) (1279, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_066_cell009 :
    qlt (1279, 1280) (10233, 10240) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1279, 1280) (10233, 10240)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (20451, 20480), (5113, 5120), (20453, 20480), (10227, 10240),
  (4091, 4096), (2557, 2560), (10229, 10240), (1023, 1024),
  (10231, 10240), (1279, 1280), (10233, 10240)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_066_cell000.1, root088_m3_q7F_vhi_066_cell000.2, root088_m3_q7F_vhi_066_cell001.1, root088_m3_q7F_vhi_066_cell001.2, root088_m3_q7F_vhi_066_cell002.1, root088_m3_q7F_vhi_066_cell002.2, root088_m3_q7F_vhi_066_cell003.1, root088_m3_q7F_vhi_066_cell003.2, root088_m3_q7F_vhi_066_cell004.1, root088_m3_q7F_vhi_066_cell004.2, root088_m3_q7F_vhi_066_cell005.1, root088_m3_q7F_vhi_066_cell005.2, root088_m3_q7F_vhi_066_cell006.1, root088_m3_q7F_vhi_066_cell006.2, root088_m3_q7F_vhi_066_cell007.1, root088_m3_q7F_vhi_066_cell007.2, root088_m3_q7F_vhi_066_cell008.1, root088_m3_q7F_vhi_066_cell008.2, root088_m3_q7F_vhi_066_cell009.1, root088_m3_q7F_vhi_066_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R003

end
