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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R004

open IK

private theorem root088_m3_q3F_zneg_053_cell000 :
    qlt (-171, 160) (-681, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-171, 160) (-681, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell001 :
    qlt (-681, 640) (-339, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-681, 640) (-339, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell002 :
    qlt (-339, 320) (-135, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-339, 320) (-135, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell003 :
    qlt (-135, 128) (-21, 20) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-135, 128) (-21, 20)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell004 :
    qlt (-21, 20) (-669, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-21, 20) (-669, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell005 :
    qlt (-669, 640) (-333, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-669, 640) (-333, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell006 :
    qlt (-333, 320) (-663, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-333, 320) (-663, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell007 :
    qlt (-663, 640) (-33, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-663, 640) (-33, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell008 :
    qlt (-33, 32) (-657, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-33, 32) (-657, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell009 :
    qlt (-657, 640) (-327, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-657, 640) (-327, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell010 :
    qlt (-327, 320) (-651, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-327, 320) (-651, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_053_cell011 :
    qlt (-651, 640) (-81, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-651, 640) (-81, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-171, 160), (-681, 640), (-339, 320), (-135, 128),
  (-21, 20), (-669, 640), (-333, 320), (-663, 640),
  (-33, 32), (-657, 640), (-327, 320), (-651, 640),
  (-81, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_053_cell000.1, root088_m3_q3F_zneg_053_cell000.2, root088_m3_q3F_zneg_053_cell001.1, root088_m3_q3F_zneg_053_cell001.2, root088_m3_q3F_zneg_053_cell002.1, root088_m3_q3F_zneg_053_cell002.2, root088_m3_q3F_zneg_053_cell003.1, root088_m3_q3F_zneg_053_cell003.2, root088_m3_q3F_zneg_053_cell004.1, root088_m3_q3F_zneg_053_cell004.2, root088_m3_q3F_zneg_053_cell005.1, root088_m3_q3F_zneg_053_cell005.2, root088_m3_q3F_zneg_053_cell006.1, root088_m3_q3F_zneg_053_cell006.2, root088_m3_q3F_zneg_053_cell007.1, root088_m3_q3F_zneg_053_cell007.2, root088_m3_q3F_zneg_053_cell008.1, root088_m3_q3F_zneg_053_cell008.2, root088_m3_q3F_zneg_053_cell009.1, root088_m3_q3F_zneg_053_cell009.2, root088_m3_q3F_zneg_053_cell010.1, root088_m3_q3F_zneg_053_cell010.2, root088_m3_q3F_zneg_053_cell011.1, root088_m3_q3F_zneg_053_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R004

end
