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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R000

open IK

private theorem root088_m3_q3F_zneg_049_cell000 :
    qlt (-207, 160) (-165, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-207, 160) (-165, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell001 :
    qlt (-165, 128) (-411, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-165, 128) (-411, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell002 :
    qlt (-411, 320) (-819, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-411, 320) (-819, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell003 :
    qlt (-819, 640) (-51, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-819, 640) (-51, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell004 :
    qlt (-51, 40) (-813, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-51, 40) (-813, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell005 :
    qlt (-813, 640) (-81, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-813, 640) (-81, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell006 :
    qlt (-81, 64) (-807, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-81, 64) (-807, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell007 :
    qlt (-807, 640) (-201, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-807, 640) (-201, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell008 :
    qlt (-201, 160) (-801, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-201, 160) (-801, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell009 :
    qlt (-801, 640) (-399, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-801, 640) (-399, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell010 :
    qlt (-399, 320) (-159, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-399, 320) (-159, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_049_cell011 :
    qlt (-159, 128) (-99, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-159, 128) (-99, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-207, 160), (-165, 128), (-411, 320), (-819, 640),
  (-51, 40), (-813, 640), (-81, 64), (-807, 640),
  (-201, 160), (-801, 640), (-399, 320), (-159, 128),
  (-99, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_049_cell000.1, root088_m3_q3F_zneg_049_cell000.2, root088_m3_q3F_zneg_049_cell001.1, root088_m3_q3F_zneg_049_cell001.2, root088_m3_q3F_zneg_049_cell002.1, root088_m3_q3F_zneg_049_cell002.2, root088_m3_q3F_zneg_049_cell003.1, root088_m3_q3F_zneg_049_cell003.2, root088_m3_q3F_zneg_049_cell004.1, root088_m3_q3F_zneg_049_cell004.2, root088_m3_q3F_zneg_049_cell005.1, root088_m3_q3F_zneg_049_cell005.2, root088_m3_q3F_zneg_049_cell006.1, root088_m3_q3F_zneg_049_cell006.2, root088_m3_q3F_zneg_049_cell007.1, root088_m3_q3F_zneg_049_cell007.2, root088_m3_q3F_zneg_049_cell008.1, root088_m3_q3F_zneg_049_cell008.2, root088_m3_q3F_zneg_049_cell009.1, root088_m3_q3F_zneg_049_cell009.2, root088_m3_q3F_zneg_049_cell010.1, root088_m3_q3F_zneg_049_cell010.2, root088_m3_q3F_zneg_049_cell011.1, root088_m3_q3F_zneg_049_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R000

end
