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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R003

open IK

private theorem root088_m3_q3F_zneg_010_cell000 :
    qlt (-735, 256) (-459, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-735, 256) (-459, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell001 :
    qlt (-459, 160) (-3669, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-459, 160) (-3669, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell002 :
    qlt (-3669, 1280) (-1833, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3669, 1280) (-1833, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell003 :
    qlt (-1833, 640) (-3663, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1833, 640) (-3663, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell004 :
    qlt (-3663, 1280) (-183, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3663, 1280) (-183, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell005 :
    qlt (-183, 64) (-3657, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-183, 64) (-3657, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell006 :
    qlt (-3657, 1280) (-1827, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3657, 1280) (-1827, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell007 :
    qlt (-1827, 640) (-3651, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1827, 640) (-3651, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell008 :
    qlt (-3651, 1280) (-57, 20) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3651, 1280) (-57, 20)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell009 :
    qlt (-57, 20) (-729, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-57, 20) (-729, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell010 :
    qlt (-729, 256) (-1821, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-729, 256) (-1821, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_010_cell011 :
    qlt (-1821, 640) (-3639, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1821, 640) (-3639, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-735, 256), (-459, 160), (-3669, 1280), (-1833, 640),
  (-3663, 1280), (-183, 64), (-3657, 1280), (-1827, 640),
  (-3651, 1280), (-57, 20), (-729, 256), (-1821, 640),
  (-3639, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_010_cell000.1, root088_m3_q3F_zneg_010_cell000.2, root088_m3_q3F_zneg_010_cell001.1, root088_m3_q3F_zneg_010_cell001.2, root088_m3_q3F_zneg_010_cell002.1, root088_m3_q3F_zneg_010_cell002.2, root088_m3_q3F_zneg_010_cell003.1, root088_m3_q3F_zneg_010_cell003.2, root088_m3_q3F_zneg_010_cell004.1, root088_m3_q3F_zneg_010_cell004.2, root088_m3_q3F_zneg_010_cell005.1, root088_m3_q3F_zneg_010_cell005.2, root088_m3_q3F_zneg_010_cell006.1, root088_m3_q3F_zneg_010_cell006.2, root088_m3_q3F_zneg_010_cell007.1, root088_m3_q3F_zneg_010_cell007.2, root088_m3_q3F_zneg_010_cell008.1, root088_m3_q3F_zneg_010_cell008.2, root088_m3_q3F_zneg_010_cell009.1, root088_m3_q3F_zneg_010_cell009.2, root088_m3_q3F_zneg_010_cell010.1, root088_m3_q3F_zneg_010_cell010.2, root088_m3_q3F_zneg_010_cell011.1, root088_m3_q3F_zneg_010_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R003

end
