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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FArc103R005

open IK

private theorem root088_m3_q3F_arc1_026_cell000 :
    qlt (245, 256) (123, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (245, 256) (123, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_026_cell001 :
    qlt (123, 128) (31, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (123, 128) (31, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_026_cell002 :
    qlt (31, 32) (125, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (31, 32) (125, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_026_cell003 :
    qlt (125, 128) (251, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (125, 128) (251, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_026_cell004 :
    qlt (251, 256) (63, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (251, 256) (63, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_026_cell005 :
    qlt (63, 64) (253, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (63, 64) (253, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) [
  (245, 256), (123, 128), (31, 32), (125, 128),
  (251, 256), (63, 64), (253, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_arc1_026_cell000.1, root088_m3_q3F_arc1_026_cell000.2, root088_m3_q3F_arc1_026_cell001.1, root088_m3_q3F_arc1_026_cell001.2, root088_m3_q3F_arc1_026_cell002.1, root088_m3_q3F_arc1_026_cell002.2, root088_m3_q3F_arc1_026_cell003.1, root088_m3_q3F_arc1_026_cell003.2, root088_m3_q3F_arc1_026_cell004.1, root088_m3_q3F_arc1_026_cell004.2, root088_m3_q3F_arc1_026_cell005.1, root088_m3_q3F_arc1_026_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FArc103R005

end
