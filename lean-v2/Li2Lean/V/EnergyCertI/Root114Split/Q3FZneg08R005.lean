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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R005

open IK

private theorem root088_m3_q3F_zneg_061_cell000 :
    qlt (-99, 160) (-393, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-99, 160) (-393, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_061_cell001 :
    qlt (-393, 640) (-39, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-393, 640) (-39, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_061_cell002 :
    qlt (-39, 64) (-387, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-39, 64) (-387, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_061_cell003 :
    qlt (-387, 640) (-3, 5) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-387, 640) (-3, 5)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-99, 160), (-393, 640), (-39, 64), (-387, 640),
  (-3, 5)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_061_cell000.1, root088_m3_q3F_zneg_061_cell000.2, root088_m3_q3F_zneg_061_cell001.1, root088_m3_q3F_zneg_061_cell001.2, root088_m3_q3F_zneg_061_cell002.1, root088_m3_q3F_zneg_061_cell002.2, root088_m3_q3F_zneg_061_cell003.1, root088_m3_q3F_zneg_061_cell003.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R005

end
