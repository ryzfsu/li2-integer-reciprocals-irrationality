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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo01R002

open IK

private theorem root088_m3_q5F_vlo_009_cell000 :
    qlt (2857, 51200) (7217, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (2857, 51200) (7217, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell001 :
    qlt (7217, 128000) (14583, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (7217, 128000) (14583, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell002 :
    qlt (14583, 256000) (3683, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (14583, 256000) (3683, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell003 :
    qlt (3683, 64000) (14881, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (3683, 64000) (14881, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell004 :
    qlt (14881, 256000) (1503, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (14881, 256000) (1503, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell005 :
    qlt (1503, 25600) (15179, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (1503, 25600) (15179, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell006 :
    qlt (15179, 256000) (479, 8000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (15179, 256000) (479, 8000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell007 :
    qlt (479, 8000) (15477, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (479, 8000) (15477, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell008 :
    qlt (15477, 256000) (7813, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (15477, 256000) (7813, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_009_cell009 :
    qlt (7813, 128000) (631, 10240) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (7813, 128000) (631, 10240)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (2857, 51200), (7217, 128000), (14583, 256000), (3683, 64000),
  (14881, 256000), (1503, 25600), (15179, 256000), (479, 8000),
  (15477, 256000), (7813, 128000), (631, 10240)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_009_cell000.1, root088_m3_q5F_vlo_009_cell000.2, root088_m3_q5F_vlo_009_cell001.1, root088_m3_q5F_vlo_009_cell001.2, root088_m3_q5F_vlo_009_cell002.1, root088_m3_q5F_vlo_009_cell002.2, root088_m3_q5F_vlo_009_cell003.1, root088_m3_q5F_vlo_009_cell003.2, root088_m3_q5F_vlo_009_cell004.1, root088_m3_q5F_vlo_009_cell004.2, root088_m3_q5F_vlo_009_cell005.1, root088_m3_q5F_vlo_009_cell005.2, root088_m3_q5F_vlo_009_cell006.1, root088_m3_q5F_vlo_009_cell006.2, root088_m3_q5F_vlo_009_cell007.1, root088_m3_q5F_vlo_009_cell007.2, root088_m3_q5F_vlo_009_cell008.1, root088_m3_q5F_vlo_009_cell008.2, root088_m3_q5F_vlo_009_cell009.1, root088_m3_q5F_vlo_009_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo01R002

end
