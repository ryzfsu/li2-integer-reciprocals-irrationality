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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo06R001

open IK

private theorem root088_m3_q3F_vlo_043_cell000 :
    qlt (1357, 4000) (43573, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1357, 4000) (43573, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell001 :
    qlt (43573, 128000) (21861, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (43573, 128000) (21861, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell002 :
    qlt (21861, 64000) (43871, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (21861, 64000) (43871, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell003 :
    qlt (43871, 128000) (2201, 6400) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (43871, 128000) (2201, 6400)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell004 :
    qlt (2201, 6400) (44169, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2201, 6400) (44169, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell005 :
    qlt (44169, 128000) (22159, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (44169, 128000) (22159, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell006 :
    qlt (22159, 64000) (44467, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (22159, 64000) (44467, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell007 :
    qlt (44467, 128000) (5577, 16000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (44467, 128000) (5577, 16000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell008 :
    qlt (5577, 16000) (8953, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (5577, 16000) (8953, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_043_cell009 :
    qlt (8953, 25600) (22457, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8953, 25600) (22457, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (1357, 4000), (43573, 128000), (21861, 64000), (43871, 128000),
  (2201, 6400), (44169, 128000), (22159, 64000), (44467, 128000),
  (5577, 16000), (8953, 25600), (22457, 64000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_043_cell000.1, root088_m3_q3F_vlo_043_cell000.2, root088_m3_q3F_vlo_043_cell001.1, root088_m3_q3F_vlo_043_cell001.2, root088_m3_q3F_vlo_043_cell002.1, root088_m3_q3F_vlo_043_cell002.2, root088_m3_q3F_vlo_043_cell003.1, root088_m3_q3F_vlo_043_cell003.2, root088_m3_q3F_vlo_043_cell004.1, root088_m3_q3F_vlo_043_cell004.2, root088_m3_q3F_vlo_043_cell005.1, root088_m3_q3F_vlo_043_cell005.2, root088_m3_q3F_vlo_043_cell006.1, root088_m3_q3F_vlo_043_cell006.2, root088_m3_q3F_vlo_043_cell007.1, root088_m3_q3F_vlo_043_cell007.2, root088_m3_q3F_vlo_043_cell008.1, root088_m3_q3F_vlo_043_cell008.2, root088_m3_q3F_vlo_043_cell009.1, root088_m3_q3F_vlo_043_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo06R001

end
