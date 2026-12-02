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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R005

open IK

private theorem root088_m3_q3F_zneg_054_cell000 :
    qlt (-81, 80) (-129, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-81, 80) (-129, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell001 :
    qlt (-129, 128) (-321, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-129, 128) (-321, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell002 :
    qlt (-321, 320) (-639, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-321, 320) (-639, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell003 :
    qlt (-639, 640) (-159, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-639, 640) (-159, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell004 :
    qlt (-159, 160) (-633, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-159, 160) (-633, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell005 :
    qlt (-633, 640) (-63, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-633, 640) (-63, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell006 :
    qlt (-63, 64) (-627, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-63, 64) (-627, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell007 :
    qlt (-627, 640) (-39, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-627, 640) (-39, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell008 :
    qlt (-39, 40) (-621, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-39, 40) (-621, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell009 :
    qlt (-621, 640) (-309, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-621, 640) (-309, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell010 :
    qlt (-309, 320) (-123, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-309, 320) (-123, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_054_cell011 :
    qlt (-123, 128) (-153, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-123, 128) (-153, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-81, 80), (-129, 128), (-321, 320), (-639, 640),
  (-159, 160), (-633, 640), (-63, 64), (-627, 640),
  (-39, 40), (-621, 640), (-309, 320), (-123, 128),
  (-153, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_054_cell000.1, root088_m3_q3F_zneg_054_cell000.2, root088_m3_q3F_zneg_054_cell001.1, root088_m3_q3F_zneg_054_cell001.2, root088_m3_q3F_zneg_054_cell002.1, root088_m3_q3F_zneg_054_cell002.2, root088_m3_q3F_zneg_054_cell003.1, root088_m3_q3F_zneg_054_cell003.2, root088_m3_q3F_zneg_054_cell004.1, root088_m3_q3F_zneg_054_cell004.2, root088_m3_q3F_zneg_054_cell005.1, root088_m3_q3F_zneg_054_cell005.2, root088_m3_q3F_zneg_054_cell006.1, root088_m3_q3F_zneg_054_cell006.2, root088_m3_q3F_zneg_054_cell007.1, root088_m3_q3F_zneg_054_cell007.2, root088_m3_q3F_zneg_054_cell008.1, root088_m3_q3F_zneg_054_cell008.2, root088_m3_q3F_zneg_054_cell009.1, root088_m3_q3F_zneg_054_cell009.2, root088_m3_q3F_zneg_054_cell010.1, root088_m3_q3F_zneg_054_cell010.2, root088_m3_q3F_zneg_054_cell011.1, root088_m3_q3F_zneg_054_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R005

end
