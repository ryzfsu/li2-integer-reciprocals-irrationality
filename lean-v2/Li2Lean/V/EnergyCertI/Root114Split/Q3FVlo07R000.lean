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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo07R000

open IK

private theorem root088_m3_q3F_vlo_049_cell000 :
    qlt (13091, 32000) (52513, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (13091, 32000) (52513, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell001 :
    qlt (52513, 128000) (26331, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (52513, 128000) (26331, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell002 :
    qlt (26331, 64000) (52811, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (26331, 64000) (52811, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell003 :
    qlt (52811, 128000) (331, 800) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (52811, 128000) (331, 800)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell004 :
    qlt (331, 800) (53109, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (331, 800) (53109, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell005 :
    qlt (53109, 128000) (26629, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (53109, 128000) (26629, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell006 :
    qlt (26629, 64000) (53407, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (26629, 64000) (53407, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell007 :
    qlt (53407, 128000) (13389, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (53407, 128000) (13389, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell008 :
    qlt (13389, 32000) (10741, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (13389, 32000) (10741, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_049_cell009 :
    qlt (10741, 25600) (26927, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (10741, 25600) (26927, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (13091, 32000), (52513, 128000), (26331, 64000), (52811, 128000),
  (331, 800), (53109, 128000), (26629, 64000), (53407, 128000),
  (13389, 32000), (10741, 25600), (26927, 64000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_049_cell000.1, root088_m3_q3F_vlo_049_cell000.2, root088_m3_q3F_vlo_049_cell001.1, root088_m3_q3F_vlo_049_cell001.2, root088_m3_q3F_vlo_049_cell002.1, root088_m3_q3F_vlo_049_cell002.2, root088_m3_q3F_vlo_049_cell003.1, root088_m3_q3F_vlo_049_cell003.2, root088_m3_q3F_vlo_049_cell004.1, root088_m3_q3F_vlo_049_cell004.2, root088_m3_q3F_vlo_049_cell005.1, root088_m3_q3F_vlo_049_cell005.2, root088_m3_q3F_vlo_049_cell006.1, root088_m3_q3F_vlo_049_cell006.2, root088_m3_q3F_vlo_049_cell007.1, root088_m3_q3F_vlo_049_cell007.2, root088_m3_q3F_vlo_049_cell008.1, root088_m3_q3F_vlo_049_cell008.2, root088_m3_q3F_vlo_049_cell009.1, root088_m3_q3F_vlo_049_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo07R000

end
