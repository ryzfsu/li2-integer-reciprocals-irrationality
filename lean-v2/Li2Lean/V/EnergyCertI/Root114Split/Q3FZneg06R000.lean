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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R000

open IK

private theorem root088_m3_q3F_zneg_042_cell000 :
    qlt (-27, 16) (-1077, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-27, 16) (-1077, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell001 :
    qlt (-1077, 640) (-537, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1077, 640) (-537, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell002 :
    qlt (-537, 320) (-1071, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-537, 320) (-1071, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell003 :
    qlt (-1071, 640) (-267, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1071, 640) (-267, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell004 :
    qlt (-267, 160) (-213, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-267, 160) (-213, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell005 :
    qlt (-213, 128) (-531, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-213, 128) (-531, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell006 :
    qlt (-531, 320) (-1059, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-531, 320) (-1059, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell007 :
    qlt (-1059, 640) (-33, 20) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1059, 640) (-33, 20)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell008 :
    qlt (-33, 20) (-1053, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-33, 20) (-1053, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell009 :
    qlt (-1053, 640) (-105, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1053, 640) (-105, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell010 :
    qlt (-105, 64) (-1047, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-105, 64) (-1047, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_042_cell011 :
    qlt (-1047, 640) (-261, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1047, 640) (-261, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-27, 16), (-1077, 640), (-537, 320), (-1071, 640),
  (-267, 160), (-213, 128), (-531, 320), (-1059, 640),
  (-33, 20), (-1053, 640), (-105, 64), (-1047, 640),
  (-261, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_042_cell000.1, root088_m3_q3F_zneg_042_cell000.2, root088_m3_q3F_zneg_042_cell001.1, root088_m3_q3F_zneg_042_cell001.2, root088_m3_q3F_zneg_042_cell002.1, root088_m3_q3F_zneg_042_cell002.2, root088_m3_q3F_zneg_042_cell003.1, root088_m3_q3F_zneg_042_cell003.2, root088_m3_q3F_zneg_042_cell004.1, root088_m3_q3F_zneg_042_cell004.2, root088_m3_q3F_zneg_042_cell005.1, root088_m3_q3F_zneg_042_cell005.2, root088_m3_q3F_zneg_042_cell006.1, root088_m3_q3F_zneg_042_cell006.2, root088_m3_q3F_zneg_042_cell007.1, root088_m3_q3F_zneg_042_cell007.2, root088_m3_q3F_zneg_042_cell008.1, root088_m3_q3F_zneg_042_cell008.2, root088_m3_q3F_zneg_042_cell009.1, root088_m3_q3F_zneg_042_cell009.2, root088_m3_q3F_zneg_042_cell010.1, root088_m3_q3F_zneg_042_cell010.2, root088_m3_q3F_zneg_042_cell011.1, root088_m3_q3F_zneg_042_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R000

end
