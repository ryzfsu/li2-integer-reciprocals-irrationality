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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R001

open IK

private theorem root088_m3_q3F_zneg_057_cell000 :
    qlt (-27, 32) (-537, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-27, 32) (-537, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell001 :
    qlt (-537, 640) (-267, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-537, 640) (-267, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell002 :
    qlt (-267, 320) (-531, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-267, 320) (-531, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell003 :
    qlt (-531, 640) (-33, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-531, 640) (-33, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell004 :
    qlt (-33, 40) (-105, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-33, 40) (-105, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell005 :
    qlt (-105, 128) (-261, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-105, 128) (-261, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell006 :
    qlt (-261, 320) (-519, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-261, 320) (-519, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell007 :
    qlt (-519, 640) (-129, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-519, 640) (-129, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell008 :
    qlt (-129, 160) (-513, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-129, 160) (-513, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell009 :
    qlt (-513, 640) (-51, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-513, 640) (-51, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell010 :
    qlt (-51, 64) (-507, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-51, 64) (-507, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_057_cell011 :
    qlt (-507, 640) (-63, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-507, 640) (-63, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-27, 32), (-537, 640), (-267, 320), (-531, 640),
  (-33, 40), (-105, 128), (-261, 320), (-519, 640),
  (-129, 160), (-513, 640), (-51, 64), (-507, 640),
  (-63, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_057_cell000.1, root088_m3_q3F_zneg_057_cell000.2, root088_m3_q3F_zneg_057_cell001.1, root088_m3_q3F_zneg_057_cell001.2, root088_m3_q3F_zneg_057_cell002.1, root088_m3_q3F_zneg_057_cell002.2, root088_m3_q3F_zneg_057_cell003.1, root088_m3_q3F_zneg_057_cell003.2, root088_m3_q3F_zneg_057_cell004.1, root088_m3_q3F_zneg_057_cell004.2, root088_m3_q3F_zneg_057_cell005.1, root088_m3_q3F_zneg_057_cell005.2, root088_m3_q3F_zneg_057_cell006.1, root088_m3_q3F_zneg_057_cell006.2, root088_m3_q3F_zneg_057_cell007.1, root088_m3_q3F_zneg_057_cell007.2, root088_m3_q3F_zneg_057_cell008.1, root088_m3_q3F_zneg_057_cell008.2, root088_m3_q3F_zneg_057_cell009.1, root088_m3_q3F_zneg_057_cell009.2, root088_m3_q3F_zneg_057_cell010.1, root088_m3_q3F_zneg_057_cell010.2, root088_m3_q3F_zneg_057_cell011.1, root088_m3_q3F_zneg_057_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R001

end
