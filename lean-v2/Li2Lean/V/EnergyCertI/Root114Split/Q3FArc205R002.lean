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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FArc205R002

open IK

private theorem root088_m3_q3F_arc2_037_cell000 :
    qlt (111, 128) (223, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (111, 128) (223, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_037_cell001 :
    qlt (223, 256) (7, 8) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (223, 256) (7, 8)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_037_cell002 :
    qlt (7, 8) (225, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (7, 8) (225, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_037_cell003 :
    qlt (225, 256) (113, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (225, 256) (113, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_037_cell004 :
    qlt (113, 128) (227, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (113, 128) (227, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc2_037_cell005 :
    qlt (227, 256) (57, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc2) (227, 256) (57, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .arc2) (kzQ 3) [
  (111, 128), (223, 256), (7, 8), (225, 256),
  (113, 128), (227, 256), (57, 64)] = true := by
  simp only [cellsOK, root088_m3_q3F_arc2_037_cell000.1, root088_m3_q3F_arc2_037_cell000.2, root088_m3_q3F_arc2_037_cell001.1, root088_m3_q3F_arc2_037_cell001.2, root088_m3_q3F_arc2_037_cell002.1, root088_m3_q3F_arc2_037_cell002.2, root088_m3_q3F_arc2_037_cell003.1, root088_m3_q3F_arc2_037_cell003.2, root088_m3_q3F_arc2_037_cell004.1, root088_m3_q3F_arc2_037_cell004.2, root088_m3_q3F_arc2_037_cell005.1, root088_m3_q3F_arc2_037_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FArc205R002

end
