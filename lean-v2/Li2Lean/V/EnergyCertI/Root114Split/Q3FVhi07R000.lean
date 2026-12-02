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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi07R000

open IK

private theorem root088_m3_q3F_vhi_049_cell000 :
    qlt (2433, 2560) (1217, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2433, 2560) (1217, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell001 :
    qlt (1217, 1280) (487, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1217, 1280) (487, 512)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell002 :
    qlt (487, 512) (609, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (487, 512) (609, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell003 :
    qlt (609, 640) (2437, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (609, 640) (2437, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell004 :
    qlt (2437, 2560) (1219, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2437, 2560) (1219, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell005 :
    qlt (1219, 1280) (2439, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1219, 1280) (2439, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell006 :
    qlt (2439, 2560) (61, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2439, 2560) (61, 64)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell007 :
    qlt (61, 64) (2441, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (61, 64) (2441, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell008 :
    qlt (2441, 2560) (1221, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2441, 2560) (1221, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_049_cell009 :
    qlt (1221, 1280) (2443, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1221, 1280) (2443, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (2433, 2560), (1217, 1280), (487, 512), (609, 640),
  (2437, 2560), (1219, 1280), (2439, 2560), (61, 64),
  (2441, 2560), (1221, 1280), (2443, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_049_cell000.1, root088_m3_q3F_vhi_049_cell000.2, root088_m3_q3F_vhi_049_cell001.1, root088_m3_q3F_vhi_049_cell001.2, root088_m3_q3F_vhi_049_cell002.1, root088_m3_q3F_vhi_049_cell002.2, root088_m3_q3F_vhi_049_cell003.1, root088_m3_q3F_vhi_049_cell003.2, root088_m3_q3F_vhi_049_cell004.1, root088_m3_q3F_vhi_049_cell004.2, root088_m3_q3F_vhi_049_cell005.1, root088_m3_q3F_vhi_049_cell005.2, root088_m3_q3F_vhi_049_cell006.1, root088_m3_q3F_vhi_049_cell006.2, root088_m3_q3F_vhi_049_cell007.1, root088_m3_q3F_vhi_049_cell007.2, root088_m3_q3F_vhi_049_cell008.1, root088_m3_q3F_vhi_049_cell008.2, root088_m3_q3F_vhi_049_cell009.1, root088_m3_q3F_vhi_049_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi07R000

end
