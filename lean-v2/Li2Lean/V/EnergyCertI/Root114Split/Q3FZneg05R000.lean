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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R000

open IK

private theorem root088_m3_q3F_zneg_035_cell000 :
    qlt (-333, 160) (-1329, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-333, 160) (-1329, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell001 :
    qlt (-1329, 640) (-663, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1329, 640) (-663, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell002 :
    qlt (-663, 320) (-1323, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-663, 320) (-1323, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell003 :
    qlt (-1323, 640) (-33, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1323, 640) (-33, 16)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell004 :
    qlt (-33, 16) (-1317, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-33, 16) (-1317, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell005 :
    qlt (-1317, 640) (-657, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1317, 640) (-657, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell006 :
    qlt (-657, 320) (-1311, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-657, 320) (-1311, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell007 :
    qlt (-1311, 640) (-327, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1311, 640) (-327, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell008 :
    qlt (-327, 160) (-261, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-327, 160) (-261, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell009 :
    qlt (-261, 128) (-651, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-261, 128) (-651, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell010 :
    qlt (-651, 320) (-1299, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-651, 320) (-1299, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_035_cell011 :
    qlt (-1299, 640) (-81, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1299, 640) (-81, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-333, 160), (-1329, 640), (-663, 320), (-1323, 640),
  (-33, 16), (-1317, 640), (-657, 320), (-1311, 640),
  (-327, 160), (-261, 128), (-651, 320), (-1299, 640),
  (-81, 40)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_035_cell000.1, root088_m3_q3F_zneg_035_cell000.2, root088_m3_q3F_zneg_035_cell001.1, root088_m3_q3F_zneg_035_cell001.2, root088_m3_q3F_zneg_035_cell002.1, root088_m3_q3F_zneg_035_cell002.2, root088_m3_q3F_zneg_035_cell003.1, root088_m3_q3F_zneg_035_cell003.2, root088_m3_q3F_zneg_035_cell004.1, root088_m3_q3F_zneg_035_cell004.2, root088_m3_q3F_zneg_035_cell005.1, root088_m3_q3F_zneg_035_cell005.2, root088_m3_q3F_zneg_035_cell006.1, root088_m3_q3F_zneg_035_cell006.2, root088_m3_q3F_zneg_035_cell007.1, root088_m3_q3F_zneg_035_cell007.2, root088_m3_q3F_zneg_035_cell008.1, root088_m3_q3F_zneg_035_cell008.2, root088_m3_q3F_zneg_035_cell009.1, root088_m3_q3F_zneg_035_cell009.2, root088_m3_q3F_zneg_035_cell010.1, root088_m3_q3F_zneg_035_cell010.2, root088_m3_q3F_zneg_035_cell011.1, root088_m3_q3F_zneg_035_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R000

end
