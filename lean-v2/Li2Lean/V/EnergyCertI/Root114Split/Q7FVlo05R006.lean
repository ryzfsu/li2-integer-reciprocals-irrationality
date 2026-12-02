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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo05R006

open IK

private theorem root088_m3_q7F_vlo_041_cell000 :
    qlt (39401, 128000) (791, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (39401, 128000) (791, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell001 :
    qlt (791, 2560) (39699, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (791, 2560) (39699, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell002 :
    qlt (39699, 128000) (4981, 16000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (39699, 128000) (4981, 16000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell003 :
    qlt (4981, 16000) (39997, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (4981, 16000) (39997, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell004 :
    qlt (39997, 128000) (20073, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (39997, 128000) (20073, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell005 :
    qlt (20073, 64000) (8059, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (20073, 64000) (8059, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell006 :
    qlt (8059, 25600) (10111, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (8059, 25600) (10111, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell007 :
    qlt (10111, 32000) (40593, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (10111, 32000) (40593, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell008 :
    qlt (40593, 128000) (20371, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (40593, 128000) (20371, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_041_cell009 :
    qlt (20371, 64000) (40891, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (20371, 64000) (40891, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (39401, 128000), (791, 2560), (39699, 128000), (4981, 16000),
  (39997, 128000), (20073, 64000), (8059, 25600), (10111, 32000),
  (40593, 128000), (20371, 64000), (40891, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_041_cell000.1, root088_m3_q7F_vlo_041_cell000.2, root088_m3_q7F_vlo_041_cell001.1, root088_m3_q7F_vlo_041_cell001.2, root088_m3_q7F_vlo_041_cell002.1, root088_m3_q7F_vlo_041_cell002.2, root088_m3_q7F_vlo_041_cell003.1, root088_m3_q7F_vlo_041_cell003.2, root088_m3_q7F_vlo_041_cell004.1, root088_m3_q7F_vlo_041_cell004.2, root088_m3_q7F_vlo_041_cell005.1, root088_m3_q7F_vlo_041_cell005.2, root088_m3_q7F_vlo_041_cell006.1, root088_m3_q7F_vlo_041_cell006.2, root088_m3_q7F_vlo_041_cell007.1, root088_m3_q7F_vlo_041_cell007.2, root088_m3_q7F_vlo_041_cell008.1, root088_m3_q7F_vlo_041_cell008.2, root088_m3_q7F_vlo_041_cell009.1, root088_m3_q7F_vlo_041_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo05R006

end
