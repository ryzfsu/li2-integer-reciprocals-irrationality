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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo00R005

open IK

private theorem root088_m3_q5F_vlo_005_cell000 :
    qlt (333, 10240) (4237, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (333, 10240) (4237, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell001 :
    qlt (4237, 128000) (8623, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (4237, 128000) (8623, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell002 :
    qlt (8623, 256000) (2193, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (8623, 256000) (2193, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell003 :
    qlt (2193, 64000) (8921, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (2193, 64000) (8921, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell004 :
    qlt (8921, 256000) (907, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (8921, 256000) (907, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell005 :
    qlt (907, 25600) (9219, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (907, 25600) (9219, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell006 :
    qlt (9219, 256000) (1171, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (9219, 256000) (1171, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell007 :
    qlt (1171, 32000) (9517, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (1171, 32000) (9517, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell008 :
    qlt (9517, 256000) (4833, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (9517, 256000) (4833, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_005_cell009 :
    qlt (4833, 128000) (1963, 51200) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (4833, 128000) (1963, 51200)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (333, 10240), (4237, 128000), (8623, 256000), (2193, 64000),
  (8921, 256000), (907, 25600), (9219, 256000), (1171, 32000),
  (9517, 256000), (4833, 128000), (1963, 51200)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_005_cell000.1, root088_m3_q5F_vlo_005_cell000.2, root088_m3_q5F_vlo_005_cell001.1, root088_m3_q5F_vlo_005_cell001.2, root088_m3_q5F_vlo_005_cell002.1, root088_m3_q5F_vlo_005_cell002.2, root088_m3_q5F_vlo_005_cell003.1, root088_m3_q5F_vlo_005_cell003.2, root088_m3_q5F_vlo_005_cell004.1, root088_m3_q5F_vlo_005_cell004.2, root088_m3_q5F_vlo_005_cell005.1, root088_m3_q5F_vlo_005_cell005.2, root088_m3_q5F_vlo_005_cell006.1, root088_m3_q5F_vlo_005_cell006.2, root088_m3_q5F_vlo_005_cell007.1, root088_m3_q5F_vlo_005_cell007.2, root088_m3_q5F_vlo_005_cell008.1, root088_m3_q5F_vlo_005_cell008.2, root088_m3_q5F_vlo_005_cell009.1, root088_m3_q5F_vlo_005_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo00R005

end
