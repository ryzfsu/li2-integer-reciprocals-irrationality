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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FArc103R006

open IK

private theorem root088_m3_q3F_arc1_027_cell000 :
    qlt (253, 256) (127, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (253, 256) (127, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_arc1_027_cell001 :
    qlt (127, 128) (1, 1) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .arc1) (127, 128) (1, 1)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .arc1) (kzQ 3) [
  (253, 256), (127, 128), (1, 1)] = true := by
  simp only [cellsOK, root088_m3_q3F_arc1_027_cell000.1, root088_m3_q3F_arc1_027_cell000.2, root088_m3_q3F_arc1_027_cell001.1, root088_m3_q3F_arc1_027_cell001.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FArc103R006

end
