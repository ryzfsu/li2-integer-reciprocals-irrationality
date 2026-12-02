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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FArc201R005

open IK

private theorem root088_m3_q3F_arc2_012_cell000 :
    qlt (9, 32) (73, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (9, 32) (73, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_012_cell001 :
    qlt (73, 256) (37, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (73, 256) (37, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_012_cell002 :
    qlt (37, 128) (75, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (37, 128) (75, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_012_cell003 :
    qlt (75, 256) (19, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (75, 256) (19, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_012_cell004 :
    qlt (19, 64) (77, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (19, 64) (77, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_012_cell005 :
    qlt (77, 256) (39, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (77, 256) (39, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .arc2) (kzQ 3) [
  (9, 32), (73, 256), (37, 128), (75, 256),
  (19, 64), (77, 256), (39, 128)] = true := by
  simp only [cellsOK, root088_m3_q3F_arc2_012_cell000.1, root088_m3_q3F_arc2_012_cell000.2, root088_m3_q3F_arc2_012_cell001.1, root088_m3_q3F_arc2_012_cell001.2, root088_m3_q3F_arc2_012_cell002.1, root088_m3_q3F_arc2_012_cell002.2, root088_m3_q3F_arc2_012_cell003.1, root088_m3_q3F_arc2_012_cell003.2, root088_m3_q3F_arc2_012_cell004.1, root088_m3_q3F_arc2_012_cell004.2, root088_m3_q3F_arc2_012_cell005.1, root088_m3_q3F_arc2_012_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FArc201R005

end
