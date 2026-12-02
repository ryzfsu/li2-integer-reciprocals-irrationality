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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R003

open IK

private theorem root088_m3_q3F_vlo_003_cell000 :
    qlt (1069, 51200) (2747, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1069, 51200) (2747, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell001 :
    qlt (2747, 128000) (5643, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2747, 128000) (5643, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell002 :
    qlt (5643, 256000) (181, 8000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (5643, 256000) (181, 8000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell003 :
    qlt (181, 8000) (5941, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (181, 8000) (5941, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell004 :
    qlt (5941, 256000) (609, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (5941, 256000) (609, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell005 :
    qlt (609, 25600) (6239, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (609, 25600) (6239, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell006 :
    qlt (6239, 256000) (1597, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6239, 256000) (1597, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell007 :
    qlt (1597, 64000) (6537, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1597, 64000) (6537, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell008 :
    qlt (6537, 256000) (3343, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6537, 256000) (3343, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_003_cell009 :
    qlt (3343, 128000) (1367, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (3343, 128000) (1367, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (1069, 51200), (2747, 128000), (5643, 256000), (181, 8000),
  (5941, 256000), (609, 25600), (6239, 256000), (1597, 64000),
  (6537, 256000), (3343, 128000), (1367, 51200)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_003_cell000.1, root088_m3_q3F_vlo_003_cell000.2, root088_m3_q3F_vlo_003_cell001.1, root088_m3_q3F_vlo_003_cell001.2, root088_m3_q3F_vlo_003_cell002.1, root088_m3_q3F_vlo_003_cell002.2, root088_m3_q3F_vlo_003_cell003.1, root088_m3_q3F_vlo_003_cell003.2, root088_m3_q3F_vlo_003_cell004.1, root088_m3_q3F_vlo_003_cell004.2, root088_m3_q3F_vlo_003_cell005.1, root088_m3_q3F_vlo_003_cell005.2, root088_m3_q3F_vlo_003_cell006.1, root088_m3_q3F_vlo_003_cell006.2, root088_m3_q3F_vlo_003_cell007.1, root088_m3_q3F_vlo_003_cell007.2, root088_m3_q3F_vlo_003_cell008.1, root088_m3_q3F_vlo_003_cell008.2, root088_m3_q3F_vlo_003_cell009.1, root088_m3_q3F_vlo_003_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R003

end
