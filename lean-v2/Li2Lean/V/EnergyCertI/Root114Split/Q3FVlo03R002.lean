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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo03R002

open IK

private theorem root088_m3_q3F_vlo_023_cell000 :
    qlt (7029, 51200) (17647, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7029, 51200) (17647, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell001 :
    qlt (17647, 128000) (35443, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (17647, 128000) (35443, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell002 :
    qlt (35443, 256000) (4449, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (35443, 256000) (4449, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell003 :
    qlt (4449, 32000) (35741, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (4449, 32000) (35741, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell004 :
    qlt (35741, 256000) (3589, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (35741, 256000) (3589, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell005 :
    qlt (3589, 25600) (36039, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (3589, 25600) (36039, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell006 :
    qlt (36039, 256000) (9047, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (36039, 256000) (9047, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell007 :
    qlt (9047, 64000) (36337, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (9047, 64000) (36337, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell008 :
    qlt (36337, 256000) (18243, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (36337, 256000) (18243, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_023_cell009 :
    qlt (18243, 128000) (7327, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (18243, 128000) (7327, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (7029, 51200), (17647, 128000), (35443, 256000), (4449, 32000),
  (35741, 256000), (3589, 25600), (36039, 256000), (9047, 64000),
  (36337, 256000), (18243, 128000), (7327, 51200)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_023_cell000.1, root088_m3_q3F_vlo_023_cell000.2, root088_m3_q3F_vlo_023_cell001.1, root088_m3_q3F_vlo_023_cell001.2, root088_m3_q3F_vlo_023_cell002.1, root088_m3_q3F_vlo_023_cell002.2, root088_m3_q3F_vlo_023_cell003.1, root088_m3_q3F_vlo_023_cell003.2, root088_m3_q3F_vlo_023_cell004.1, root088_m3_q3F_vlo_023_cell004.2, root088_m3_q3F_vlo_023_cell005.1, root088_m3_q3F_vlo_023_cell005.2, root088_m3_q3F_vlo_023_cell006.1, root088_m3_q3F_vlo_023_cell006.2, root088_m3_q3F_vlo_023_cell007.1, root088_m3_q3F_vlo_023_cell007.2, root088_m3_q3F_vlo_023_cell008.1, root088_m3_q3F_vlo_023_cell008.2, root088_m3_q3F_vlo_023_cell009.1, root088_m3_q3F_vlo_023_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo03R002

end
