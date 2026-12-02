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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo06R004

open IK

private theorem root088_m3_q6F_vlo_046_cell000 :
    qlt (45957, 128000) (23053, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (45957, 128000) (23053, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell001 :
    qlt (23053, 64000) (9251, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (23053, 64000) (9251, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell002 :
    qlt (9251, 25600) (11601, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (9251, 25600) (11601, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell003 :
    qlt (11601, 32000) (46553, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (11601, 32000) (46553, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell004 :
    qlt (46553, 128000) (23351, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (46553, 128000) (23351, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell005 :
    qlt (23351, 64000) (46851, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (23351, 64000) (46851, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell006 :
    qlt (46851, 128000) (47, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (46851, 128000) (47, 128)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell007 :
    qlt (47, 128) (47149, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (47, 128) (47149, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell008 :
    qlt (47149, 128000) (23649, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (47149, 128000) (23649, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_046_cell009 :
    qlt (23649, 64000) (47447, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (23649, 64000) (47447, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (45957, 128000), (23053, 64000), (9251, 25600), (11601, 32000),
  (46553, 128000), (23351, 64000), (46851, 128000), (47, 128),
  (47149, 128000), (23649, 64000), (47447, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_046_cell000.1, root088_m3_q6F_vlo_046_cell000.2, root088_m3_q6F_vlo_046_cell001.1, root088_m3_q6F_vlo_046_cell001.2, root088_m3_q6F_vlo_046_cell002.1, root088_m3_q6F_vlo_046_cell002.2, root088_m3_q6F_vlo_046_cell003.1, root088_m3_q6F_vlo_046_cell003.2, root088_m3_q6F_vlo_046_cell004.1, root088_m3_q6F_vlo_046_cell004.2, root088_m3_q6F_vlo_046_cell005.1, root088_m3_q6F_vlo_046_cell005.2, root088_m3_q6F_vlo_046_cell006.1, root088_m3_q6F_vlo_046_cell006.2, root088_m3_q6F_vlo_046_cell007.1, root088_m3_q6F_vlo_046_cell007.2, root088_m3_q6F_vlo_046_cell008.1, root088_m3_q6F_vlo_046_cell008.2, root088_m3_q6F_vlo_046_cell009.1, root088_m3_q6F_vlo_046_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo06R004

end
