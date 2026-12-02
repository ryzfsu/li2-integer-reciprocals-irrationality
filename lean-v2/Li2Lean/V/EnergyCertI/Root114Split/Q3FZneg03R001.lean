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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R001

open IK

private theorem root088_m3_q3F_zneg_022_cell000 :
    qlt (-3243, 1280) (-81, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3243, 1280) (-81, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell001 :
    qlt (-81, 32) (-3237, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-81, 32) (-3237, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell002 :
    qlt (-3237, 1280) (-1617, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3237, 1280) (-1617, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell003 :
    qlt (-1617, 640) (-3231, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1617, 640) (-3231, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell004 :
    qlt (-3231, 1280) (-807, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3231, 1280) (-807, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell005 :
    qlt (-807, 320) (-645, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-807, 320) (-645, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell006 :
    qlt (-645, 256) (-1611, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-645, 256) (-1611, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell007 :
    qlt (-1611, 640) (-3219, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1611, 640) (-3219, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell008 :
    qlt (-3219, 1280) (-201, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3219, 1280) (-201, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell009 :
    qlt (-201, 80) (-3213, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-201, 80) (-3213, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell010 :
    qlt (-3213, 1280) (-321, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3213, 1280) (-321, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_022_cell011 :
    qlt (-321, 128) (-3207, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-321, 128) (-3207, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3243, 1280), (-81, 32), (-3237, 1280), (-1617, 640),
  (-3231, 1280), (-807, 320), (-645, 256), (-1611, 640),
  (-3219, 1280), (-201, 80), (-3213, 1280), (-321, 128),
  (-3207, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_022_cell000.1, root088_m3_q3F_zneg_022_cell000.2, root088_m3_q3F_zneg_022_cell001.1, root088_m3_q3F_zneg_022_cell001.2, root088_m3_q3F_zneg_022_cell002.1, root088_m3_q3F_zneg_022_cell002.2, root088_m3_q3F_zneg_022_cell003.1, root088_m3_q3F_zneg_022_cell003.2, root088_m3_q3F_zneg_022_cell004.1, root088_m3_q3F_zneg_022_cell004.2, root088_m3_q3F_zneg_022_cell005.1, root088_m3_q3F_zneg_022_cell005.2, root088_m3_q3F_zneg_022_cell006.1, root088_m3_q3F_zneg_022_cell006.2, root088_m3_q3F_zneg_022_cell007.1, root088_m3_q3F_zneg_022_cell007.2, root088_m3_q3F_zneg_022_cell008.1, root088_m3_q3F_zneg_022_cell008.2, root088_m3_q3F_zneg_022_cell009.1, root088_m3_q3F_zneg_022_cell009.2, root088_m3_q3F_zneg_022_cell010.1, root088_m3_q3F_zneg_022_cell010.2, root088_m3_q3F_zneg_022_cell011.1, root088_m3_q3F_zneg_022_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R001

end
