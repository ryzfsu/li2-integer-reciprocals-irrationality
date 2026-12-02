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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo07R004

open IK

private theorem root088_m3_q7F_vlo_053_cell000 :
    qlt (57281, 128000) (5743, 12800) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (57281, 128000) (5743, 12800)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell001 :
    qlt (5743, 12800) (57579, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (5743, 12800) (57579, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell002 :
    qlt (57579, 128000) (451, 1000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (57579, 128000) (451, 1000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell003 :
    qlt (451, 1000) (57877, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (451, 1000) (57877, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell004 :
    qlt (57877, 128000) (29013, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (57877, 128000) (29013, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell005 :
    qlt (29013, 64000) (2327, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (29013, 64000) (2327, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell006 :
    qlt (2327, 5120) (14581, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (2327, 5120) (14581, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell007 :
    qlt (14581, 32000) (58473, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (14581, 32000) (58473, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell008 :
    qlt (58473, 128000) (29311, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (58473, 128000) (29311, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_053_cell009 :
    qlt (29311, 64000) (58771, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (29311, 64000) (58771, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (57281, 128000), (5743, 12800), (57579, 128000), (451, 1000),
  (57877, 128000), (29013, 64000), (2327, 5120), (14581, 32000),
  (58473, 128000), (29311, 64000), (58771, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_053_cell000.1, root088_m3_q7F_vlo_053_cell000.2, root088_m3_q7F_vlo_053_cell001.1, root088_m3_q7F_vlo_053_cell001.2, root088_m3_q7F_vlo_053_cell002.1, root088_m3_q7F_vlo_053_cell002.2, root088_m3_q7F_vlo_053_cell003.1, root088_m3_q7F_vlo_053_cell003.2, root088_m3_q7F_vlo_053_cell004.1, root088_m3_q7F_vlo_053_cell004.2, root088_m3_q7F_vlo_053_cell005.1, root088_m3_q7F_vlo_053_cell005.2, root088_m3_q7F_vlo_053_cell006.1, root088_m3_q7F_vlo_053_cell006.2, root088_m3_q7F_vlo_053_cell007.1, root088_m3_q7F_vlo_053_cell007.2, root088_m3_q7F_vlo_053_cell008.1, root088_m3_q7F_vlo_053_cell008.2, root088_m3_q7F_vlo_053_cell009.1, root088_m3_q7F_vlo_053_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo07R004

end
