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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R003

open IK

private theorem root088_m3_q3F_zneg_031_cell000 :
    qlt (-2919, 1280) (-729, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2919, 1280) (-729, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell001 :
    qlt (-729, 320) (-291, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-729, 320) (-291, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell002 :
    qlt (-291, 128) (-363, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-291, 128) (-363, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell003 :
    qlt (-363, 160) (-1449, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-363, 160) (-1449, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell004 :
    qlt (-1449, 640) (-723, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1449, 640) (-723, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell005 :
    qlt (-723, 320) (-2889, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-723, 320) (-2889, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell006 :
    qlt (-2889, 1280) (-1443, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2889, 1280) (-1443, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell007 :
    qlt (-1443, 640) (-2883, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1443, 640) (-2883, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell008 :
    qlt (-2883, 1280) (-9, 4) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2883, 1280) (-9, 4)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell009 :
    qlt (-9, 4) (-2877, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-9, 4) (-2877, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell010 :
    qlt (-2877, 1280) (-1437, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2877, 1280) (-1437, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_031_cell011 :
    qlt (-1437, 640) (-2871, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1437, 640) (-2871, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-2919, 1280), (-729, 320), (-291, 128), (-363, 160),
  (-1449, 640), (-723, 320), (-2889, 1280), (-1443, 640),
  (-2883, 1280), (-9, 4), (-2877, 1280), (-1437, 640),
  (-2871, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_031_cell000.1, root088_m3_q3F_zneg_031_cell000.2, root088_m3_q3F_zneg_031_cell001.1, root088_m3_q3F_zneg_031_cell001.2, root088_m3_q3F_zneg_031_cell002.1, root088_m3_q3F_zneg_031_cell002.2, root088_m3_q3F_zneg_031_cell003.1, root088_m3_q3F_zneg_031_cell003.2, root088_m3_q3F_zneg_031_cell004.1, root088_m3_q3F_zneg_031_cell004.2, root088_m3_q3F_zneg_031_cell005.1, root088_m3_q3F_zneg_031_cell005.2, root088_m3_q3F_zneg_031_cell006.1, root088_m3_q3F_zneg_031_cell006.2, root088_m3_q3F_zneg_031_cell007.1, root088_m3_q3F_zneg_031_cell007.2, root088_m3_q3F_zneg_031_cell008.1, root088_m3_q3F_zneg_031_cell008.2, root088_m3_q3F_zneg_031_cell009.1, root088_m3_q3F_zneg_031_cell009.2, root088_m3_q3F_zneg_031_cell010.1, root088_m3_q3F_zneg_031_cell010.2, root088_m3_q3F_zneg_031_cell011.1, root088_m3_q3F_zneg_031_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R003

end
