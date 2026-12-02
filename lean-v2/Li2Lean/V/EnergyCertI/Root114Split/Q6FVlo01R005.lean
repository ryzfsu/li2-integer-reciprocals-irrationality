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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo01R005

open IK

private theorem root088_m3_q6F_vlo_012_cell000 :
    qlt (9303, 128000) (3751, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (9303, 128000) (3751, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell001 :
    qlt (3751, 51200) (2363, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3751, 51200) (2363, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell002 :
    qlt (2363, 32000) (19053, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2363, 32000) (19053, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell003 :
    qlt (19053, 256000) (9601, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (19053, 256000) (9601, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell004 :
    qlt (9601, 128000) (19351, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (9601, 128000) (19351, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell005 :
    qlt (19351, 256000) (39, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (19351, 256000) (39, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell006 :
    qlt (39, 512) (19649, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (39, 512) (19649, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell007 :
    qlt (19649, 256000) (9899, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (19649, 256000) (9899, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell008 :
    qlt (9899, 128000) (19947, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (9899, 128000) (19947, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_012_cell009 :
    qlt (19947, 256000) (157, 2000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (19947, 256000) (157, 2000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (9303, 128000), (3751, 51200), (2363, 32000), (19053, 256000),
  (9601, 128000), (19351, 256000), (39, 512), (19649, 256000),
  (9899, 128000), (19947, 256000), (157, 2000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_012_cell000.1, root088_m3_q6F_vlo_012_cell000.2, root088_m3_q6F_vlo_012_cell001.1, root088_m3_q6F_vlo_012_cell001.2, root088_m3_q6F_vlo_012_cell002.1, root088_m3_q6F_vlo_012_cell002.2, root088_m3_q6F_vlo_012_cell003.1, root088_m3_q6F_vlo_012_cell003.2, root088_m3_q6F_vlo_012_cell004.1, root088_m3_q6F_vlo_012_cell004.2, root088_m3_q6F_vlo_012_cell005.1, root088_m3_q6F_vlo_012_cell005.2, root088_m3_q6F_vlo_012_cell006.1, root088_m3_q6F_vlo_012_cell006.2, root088_m3_q6F_vlo_012_cell007.1, root088_m3_q6F_vlo_012_cell007.2, root088_m3_q6F_vlo_012_cell008.1, root088_m3_q6F_vlo_012_cell008.2, root088_m3_q6F_vlo_012_cell009.1, root088_m3_q6F_vlo_012_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo01R005

end
