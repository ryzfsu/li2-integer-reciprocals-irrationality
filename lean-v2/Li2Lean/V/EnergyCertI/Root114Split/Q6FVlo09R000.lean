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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo09R000

open IK

private theorem root088_m3_q6F_vlo_063_cell000 :
    qlt (71287, 128000) (17859, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (71287, 128000) (17859, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell001 :
    qlt (17859, 32000) (14317, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (17859, 32000) (14317, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell002 :
    qlt (14317, 25600) (35867, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (14317, 25600) (35867, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell003 :
    qlt (35867, 64000) (71883, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (35867, 64000) (71883, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell004 :
    qlt (71883, 128000) (2251, 4000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (71883, 128000) (2251, 4000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell005 :
    qlt (2251, 4000) (72181, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2251, 4000) (72181, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell006 :
    qlt (72181, 128000) (7233, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (72181, 128000) (7233, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell007 :
    qlt (7233, 12800) (72479, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7233, 12800) (72479, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell008 :
    qlt (72479, 128000) (18157, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (72479, 128000) (18157, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_063_cell009 :
    qlt (18157, 32000) (72777, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (18157, 32000) (72777, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (71287, 128000), (17859, 32000), (14317, 25600), (35867, 64000),
  (71883, 128000), (2251, 4000), (72181, 128000), (7233, 12800),
  (72479, 128000), (18157, 32000), (72777, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_063_cell000.1, root088_m3_q6F_vlo_063_cell000.2, root088_m3_q6F_vlo_063_cell001.1, root088_m3_q6F_vlo_063_cell001.2, root088_m3_q6F_vlo_063_cell002.1, root088_m3_q6F_vlo_063_cell002.2, root088_m3_q6F_vlo_063_cell003.1, root088_m3_q6F_vlo_063_cell003.2, root088_m3_q6F_vlo_063_cell004.1, root088_m3_q6F_vlo_063_cell004.2, root088_m3_q6F_vlo_063_cell005.1, root088_m3_q6F_vlo_063_cell005.2, root088_m3_q6F_vlo_063_cell006.1, root088_m3_q6F_vlo_063_cell006.2, root088_m3_q6F_vlo_063_cell007.1, root088_m3_q6F_vlo_063_cell007.2, root088_m3_q6F_vlo_063_cell008.1, root088_m3_q6F_vlo_063_cell008.2, root088_m3_q6F_vlo_063_cell009.1, root088_m3_q6F_vlo_063_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo09R000

end
