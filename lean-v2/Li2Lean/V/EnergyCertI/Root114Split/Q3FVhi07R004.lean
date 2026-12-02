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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi07R004

open IK

private theorem root088_m3_q3F_vhi_053_cell000 :
    qlt (2473, 2560) (1237, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2473, 2560) (1237, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell001 :
    qlt (1237, 1280) (495, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1237, 1280) (495, 512)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell002 :
    qlt (495, 512) (619, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (495, 512) (619, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell003 :
    qlt (619, 640) (2477, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (619, 640) (2477, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell004 :
    qlt (2477, 2560) (1239, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2477, 2560) (1239, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell005 :
    qlt (1239, 1280) (2479, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1239, 1280) (2479, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell006 :
    qlt (2479, 2560) (31, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2479, 2560) (31, 32)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell007 :
    qlt (31, 32) (2481, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (31, 32) (2481, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell008 :
    qlt (2481, 2560) (1241, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2481, 2560) (1241, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_053_cell009 :
    qlt (1241, 1280) (2483, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1241, 1280) (2483, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (2473, 2560), (1237, 1280), (495, 512), (619, 640),
  (2477, 2560), (1239, 1280), (2479, 2560), (31, 32),
  (2481, 2560), (1241, 1280), (2483, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_053_cell000.1, root088_m3_q3F_vhi_053_cell000.2, root088_m3_q3F_vhi_053_cell001.1, root088_m3_q3F_vhi_053_cell001.2, root088_m3_q3F_vhi_053_cell002.1, root088_m3_q3F_vhi_053_cell002.2, root088_m3_q3F_vhi_053_cell003.1, root088_m3_q3F_vhi_053_cell003.2, root088_m3_q3F_vhi_053_cell004.1, root088_m3_q3F_vhi_053_cell004.2, root088_m3_q3F_vhi_053_cell005.1, root088_m3_q3F_vhi_053_cell005.2, root088_m3_q3F_vhi_053_cell006.1, root088_m3_q3F_vhi_053_cell006.2, root088_m3_q3F_vhi_053_cell007.1, root088_m3_q3F_vhi_053_cell007.2, root088_m3_q3F_vhi_053_cell008.1, root088_m3_q3F_vhi_053_cell008.2, root088_m3_q3F_vhi_053_cell009.1, root088_m3_q3F_vhi_053_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi07R004

end
