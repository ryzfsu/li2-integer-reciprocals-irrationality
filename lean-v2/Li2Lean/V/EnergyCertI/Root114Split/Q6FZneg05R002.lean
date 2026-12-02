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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R002

open IK

private theorem root088_m3_q6F_zneg_032_cell000 :
    qlt (-1131, 256) (-22593, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1131, 256) (-22593, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell001 :
    qlt (-22593, 5120) (-11283, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22593, 5120) (-11283, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell002 :
    qlt (-11283, 2560) (-22539, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11283, 2560) (-22539, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell003 :
    qlt (-22539, 5120) (-1407, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22539, 5120) (-1407, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell004 :
    qlt (-1407, 320) (-4497, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1407, 320) (-4497, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell005 :
    qlt (-4497, 1024) (-11229, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4497, 1024) (-11229, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell006 :
    qlt (-11229, 2560) (-22431, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11229, 2560) (-22431, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell007 :
    qlt (-22431, 5120) (-5601, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22431, 5120) (-5601, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell008 :
    qlt (-5601, 1280) (-22377, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5601, 1280) (-22377, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell009 :
    qlt (-22377, 5120) (-2235, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22377, 5120) (-2235, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell010 :
    qlt (-2235, 512) (-22323, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2235, 512) (-22323, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell011 :
    qlt (-22323, 5120) (-2787, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22323, 5120) (-2787, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_032_cell012 :
    qlt (-2787, 640) (-22269, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2787, 640) (-22269, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-1131, 256), (-22593, 5120), (-11283, 2560), (-22539, 5120),
  (-1407, 320), (-4497, 1024), (-11229, 2560), (-22431, 5120),
  (-5601, 1280), (-22377, 5120), (-2235, 512), (-22323, 5120),
  (-2787, 640), (-22269, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_032_cell000.1, root088_m3_q6F_zneg_032_cell000.2, root088_m3_q6F_zneg_032_cell001.1, root088_m3_q6F_zneg_032_cell001.2, root088_m3_q6F_zneg_032_cell002.1, root088_m3_q6F_zneg_032_cell002.2, root088_m3_q6F_zneg_032_cell003.1, root088_m3_q6F_zneg_032_cell003.2, root088_m3_q6F_zneg_032_cell004.1, root088_m3_q6F_zneg_032_cell004.2, root088_m3_q6F_zneg_032_cell005.1, root088_m3_q6F_zneg_032_cell005.2, root088_m3_q6F_zneg_032_cell006.1, root088_m3_q6F_zneg_032_cell006.2, root088_m3_q6F_zneg_032_cell007.1, root088_m3_q6F_zneg_032_cell007.2, root088_m3_q6F_zneg_032_cell008.1, root088_m3_q6F_zneg_032_cell008.2, root088_m3_q6F_zneg_032_cell009.1, root088_m3_q6F_zneg_032_cell009.2, root088_m3_q6F_zneg_032_cell010.1, root088_m3_q6F_zneg_032_cell010.2, root088_m3_q6F_zneg_032_cell011.1, root088_m3_q6F_zneg_032_cell011.2, root088_m3_q6F_zneg_032_cell012.1, root088_m3_q6F_zneg_032_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R002

end
