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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi07R000

open IK

private theorem root088_m3_q6F_vhi_049_cell000 :
    qlt (485, 512) (1213, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (485, 512) (1213, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell001 :
    qlt (1213, 1280) (2427, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1213, 1280) (2427, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell002 :
    qlt (2427, 2560) (607, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2427, 2560) (607, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell003 :
    qlt (607, 640) (2429, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (607, 640) (2429, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell004 :
    qlt (2429, 2560) (243, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2429, 2560) (243, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell005 :
    qlt (243, 256) (2431, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (243, 256) (2431, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell006 :
    qlt (2431, 2560) (19, 20) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2431, 2560) (19, 20)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell007 :
    qlt (19, 20) (2433, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (19, 20) (2433, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell008 :
    qlt (2433, 2560) (1217, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2433, 2560) (1217, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_049_cell009 :
    qlt (1217, 1280) (487, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1217, 1280) (487, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (485, 512), (1213, 1280), (2427, 2560), (607, 640),
  (2429, 2560), (243, 256), (2431, 2560), (19, 20),
  (2433, 2560), (1217, 1280), (487, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_049_cell000.1, root088_m3_q6F_vhi_049_cell000.2, root088_m3_q6F_vhi_049_cell001.1, root088_m3_q6F_vhi_049_cell001.2, root088_m3_q6F_vhi_049_cell002.1, root088_m3_q6F_vhi_049_cell002.2, root088_m3_q6F_vhi_049_cell003.1, root088_m3_q6F_vhi_049_cell003.2, root088_m3_q6F_vhi_049_cell004.1, root088_m3_q6F_vhi_049_cell004.2, root088_m3_q6F_vhi_049_cell005.1, root088_m3_q6F_vhi_049_cell005.2, root088_m3_q6F_vhi_049_cell006.1, root088_m3_q6F_vhi_049_cell006.2, root088_m3_q6F_vhi_049_cell007.1, root088_m3_q6F_vhi_049_cell007.2, root088_m3_q6F_vhi_049_cell008.1, root088_m3_q6F_vhi_049_cell008.2, root088_m3_q6F_vhi_049_cell009.1, root088_m3_q6F_vhi_049_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi07R000

end
