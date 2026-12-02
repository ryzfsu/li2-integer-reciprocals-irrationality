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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo07R004

open IK

private theorem root088_m3_q3F_vlo_053_cell000 :
    qlt (14581, 32000) (58473, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (14581, 32000) (58473, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell001 :
    qlt (58473, 128000) (29311, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (58473, 128000) (29311, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell002 :
    qlt (29311, 64000) (58771, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (29311, 64000) (58771, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell003 :
    qlt (58771, 128000) (1473, 3200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (58771, 128000) (1473, 3200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell004 :
    qlt (1473, 3200) (59069, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1473, 3200) (59069, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell005 :
    qlt (59069, 128000) (29609, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (59069, 128000) (29609, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell006 :
    qlt (29609, 64000) (59367, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (29609, 64000) (59367, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell007 :
    qlt (59367, 128000) (14879, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (59367, 128000) (14879, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell008 :
    qlt (14879, 32000) (11933, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (14879, 32000) (11933, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_053_cell009 :
    qlt (11933, 25600) (29907, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (11933, 25600) (29907, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (14581, 32000), (58473, 128000), (29311, 64000), (58771, 128000),
  (1473, 3200), (59069, 128000), (29609, 64000), (59367, 128000),
  (14879, 32000), (11933, 25600), (29907, 64000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_053_cell000.1, root088_m3_q3F_vlo_053_cell000.2, root088_m3_q3F_vlo_053_cell001.1, root088_m3_q3F_vlo_053_cell001.2, root088_m3_q3F_vlo_053_cell002.1, root088_m3_q3F_vlo_053_cell002.2, root088_m3_q3F_vlo_053_cell003.1, root088_m3_q3F_vlo_053_cell003.2, root088_m3_q3F_vlo_053_cell004.1, root088_m3_q3F_vlo_053_cell004.2, root088_m3_q3F_vlo_053_cell005.1, root088_m3_q3F_vlo_053_cell005.2, root088_m3_q3F_vlo_053_cell006.1, root088_m3_q3F_vlo_053_cell006.2, root088_m3_q3F_vlo_053_cell007.1, root088_m3_q3F_vlo_053_cell007.2, root088_m3_q3F_vlo_053_cell008.1, root088_m3_q3F_vlo_053_cell008.2, root088_m3_q3F_vlo_053_cell009.1, root088_m3_q3F_vlo_053_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo07R004

end
