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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo01R001

open IK

private theorem root088_m3_q6F_vlo_008_cell000 :
    qlt (6323, 128000) (2559, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6323, 128000) (2559, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell001 :
    qlt (2559, 51200) (809, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2559, 51200) (809, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell002 :
    qlt (809, 16000) (13093, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (809, 16000) (13093, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell003 :
    qlt (13093, 256000) (6621, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13093, 256000) (6621, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell004 :
    qlt (6621, 128000) (13391, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6621, 128000) (13391, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell005 :
    qlt (13391, 256000) (677, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13391, 256000) (677, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell006 :
    qlt (677, 12800) (13689, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (677, 12800) (13689, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell007 :
    qlt (13689, 256000) (6919, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13689, 256000) (6919, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell008 :
    qlt (6919, 128000) (13987, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6919, 128000) (13987, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_008_cell009 :
    qlt (13987, 256000) (1767, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13987, 256000) (1767, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (6323, 128000), (2559, 51200), (809, 16000), (13093, 256000),
  (6621, 128000), (13391, 256000), (677, 12800), (13689, 256000),
  (6919, 128000), (13987, 256000), (1767, 32000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_008_cell000.1, root088_m3_q6F_vlo_008_cell000.2, root088_m3_q6F_vlo_008_cell001.1, root088_m3_q6F_vlo_008_cell001.2, root088_m3_q6F_vlo_008_cell002.1, root088_m3_q6F_vlo_008_cell002.2, root088_m3_q6F_vlo_008_cell003.1, root088_m3_q6F_vlo_008_cell003.2, root088_m3_q6F_vlo_008_cell004.1, root088_m3_q6F_vlo_008_cell004.2, root088_m3_q6F_vlo_008_cell005.1, root088_m3_q6F_vlo_008_cell005.2, root088_m3_q6F_vlo_008_cell006.1, root088_m3_q6F_vlo_008_cell006.2, root088_m3_q6F_vlo_008_cell007.1, root088_m3_q6F_vlo_008_cell007.2, root088_m3_q6F_vlo_008_cell008.1, root088_m3_q6F_vlo_008_cell008.2, root088_m3_q6F_vlo_008_cell009.1, root088_m3_q6F_vlo_008_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo01R001

end
