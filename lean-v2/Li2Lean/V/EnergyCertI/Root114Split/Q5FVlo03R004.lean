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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo03R004

open IK

private theorem root088_m3_q5F_vlo_025_cell000 :
    qlt (305, 2048) (19137, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (305, 2048) (19137, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell001 :
    qlt (19137, 128000) (38423, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (19137, 128000) (38423, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell002 :
    qlt (38423, 256000) (9643, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (38423, 256000) (9643, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell003 :
    qlt (9643, 64000) (38721, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (9643, 64000) (38721, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell004 :
    qlt (38721, 256000) (3887, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (38721, 256000) (3887, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell005 :
    qlt (3887, 25600) (39019, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (3887, 25600) (39019, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell006 :
    qlt (39019, 256000) (153, 1000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (39019, 256000) (153, 1000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell007 :
    qlt (153, 1000) (39317, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (153, 1000) (39317, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell008 :
    qlt (39317, 256000) (19733, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (39317, 256000) (19733, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_025_cell009 :
    qlt (19733, 128000) (7923, 51200) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (19733, 128000) (7923, 51200)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (305, 2048), (19137, 128000), (38423, 256000), (9643, 64000),
  (38721, 256000), (3887, 25600), (39019, 256000), (153, 1000),
  (39317, 256000), (19733, 128000), (7923, 51200)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_025_cell000.1, root088_m3_q5F_vlo_025_cell000.2, root088_m3_q5F_vlo_025_cell001.1, root088_m3_q5F_vlo_025_cell001.2, root088_m3_q5F_vlo_025_cell002.1, root088_m3_q5F_vlo_025_cell002.2, root088_m3_q5F_vlo_025_cell003.1, root088_m3_q5F_vlo_025_cell003.2, root088_m3_q5F_vlo_025_cell004.1, root088_m3_q5F_vlo_025_cell004.2, root088_m3_q5F_vlo_025_cell005.1, root088_m3_q5F_vlo_025_cell005.2, root088_m3_q5F_vlo_025_cell006.1, root088_m3_q5F_vlo_025_cell006.2, root088_m3_q5F_vlo_025_cell007.1, root088_m3_q5F_vlo_025_cell007.2, root088_m3_q5F_vlo_025_cell008.1, root088_m3_q5F_vlo_025_cell008.2, root088_m3_q5F_vlo_025_cell009.1, root088_m3_q5F_vlo_025_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo03R004

end
