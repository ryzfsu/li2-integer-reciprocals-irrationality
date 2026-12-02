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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R003

open IK

private theorem root088_m3_q3F_zneg_017_cell000 :
    qlt (-3423, 1280) (-171, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3423, 1280) (-171, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell001 :
    qlt (-171, 64) (-3417, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-171, 64) (-3417, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell002 :
    qlt (-3417, 1280) (-1707, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3417, 1280) (-1707, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell003 :
    qlt (-1707, 640) (-3411, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1707, 640) (-3411, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell004 :
    qlt (-3411, 1280) (-213, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3411, 1280) (-213, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell005 :
    qlt (-213, 80) (-681, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-213, 80) (-681, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell006 :
    qlt (-681, 256) (-1701, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-681, 256) (-1701, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell007 :
    qlt (-1701, 640) (-3399, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1701, 640) (-3399, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell008 :
    qlt (-3399, 1280) (-849, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3399, 1280) (-849, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell009 :
    qlt (-849, 320) (-3393, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-849, 320) (-3393, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell010 :
    qlt (-3393, 1280) (-339, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3393, 1280) (-339, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_017_cell011 :
    qlt (-339, 128) (-3387, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-339, 128) (-3387, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3423, 1280), (-171, 64), (-3417, 1280), (-1707, 640),
  (-3411, 1280), (-213, 80), (-681, 256), (-1701, 640),
  (-3399, 1280), (-849, 320), (-3393, 1280), (-339, 128),
  (-3387, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_017_cell000.1, root088_m3_q3F_zneg_017_cell000.2, root088_m3_q3F_zneg_017_cell001.1, root088_m3_q3F_zneg_017_cell001.2, root088_m3_q3F_zneg_017_cell002.1, root088_m3_q3F_zneg_017_cell002.2, root088_m3_q3F_zneg_017_cell003.1, root088_m3_q3F_zneg_017_cell003.2, root088_m3_q3F_zneg_017_cell004.1, root088_m3_q3F_zneg_017_cell004.2, root088_m3_q3F_zneg_017_cell005.1, root088_m3_q3F_zneg_017_cell005.2, root088_m3_q3F_zneg_017_cell006.1, root088_m3_q3F_zneg_017_cell006.2, root088_m3_q3F_zneg_017_cell007.1, root088_m3_q3F_zneg_017_cell007.2, root088_m3_q3F_zneg_017_cell008.1, root088_m3_q3F_zneg_017_cell008.2, root088_m3_q3F_zneg_017_cell009.1, root088_m3_q3F_zneg_017_cell009.2, root088_m3_q3F_zneg_017_cell010.1, root088_m3_q3F_zneg_017_cell010.2, root088_m3_q3F_zneg_017_cell011.1, root088_m3_q3F_zneg_017_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R003

end
