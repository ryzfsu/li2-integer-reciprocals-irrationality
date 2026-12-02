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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FArc101R001

open IK

private theorem root088_m3_q3F_arc1_008_cell000 :
    qlt (17, 32) (137, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (17, 32) (137, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_008_cell001 :
    qlt (137, 256) (69, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (137, 256) (69, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_008_cell002 :
    qlt (69, 128) (139, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (69, 128) (139, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_008_cell003 :
    qlt (139, 256) (35, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (139, 256) (35, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_008_cell004 :
    qlt (35, 64) (141, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (35, 64) (141, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_008_cell005 :
    qlt (141, 256) (71, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (141, 256) (71, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) [
  (17, 32), (137, 256), (69, 128), (139, 256),
  (35, 64), (141, 256), (71, 128)] = true := by
  simp only [cellsOK, root088_m3_q3F_arc1_008_cell000.1, root088_m3_q3F_arc1_008_cell000.2, root088_m3_q3F_arc1_008_cell001.1, root088_m3_q3F_arc1_008_cell001.2, root088_m3_q3F_arc1_008_cell002.1, root088_m3_q3F_arc1_008_cell002.2, root088_m3_q3F_arc1_008_cell003.1, root088_m3_q3F_arc1_008_cell003.2, root088_m3_q3F_arc1_008_cell004.1, root088_m3_q3F_arc1_008_cell004.2, root088_m3_q3F_arc1_008_cell005.1, root088_m3_q3F_arc1_008_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FArc101R001

end
