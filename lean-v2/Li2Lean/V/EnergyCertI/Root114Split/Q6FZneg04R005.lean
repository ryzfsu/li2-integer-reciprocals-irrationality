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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R005

open IK

private theorem root088_m3_q6F_zneg_029_cell000 :
    qlt (-23673, 5120) (-11823, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23673, 5120) (-11823, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell001 :
    qlt (-11823, 2560) (-23619, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11823, 2560) (-23619, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell002 :
    qlt (-23619, 5120) (-2949, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23619, 5120) (-2949, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell003 :
    qlt (-2949, 640) (-4713, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2949, 640) (-4713, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell004 :
    qlt (-4713, 1024) (-11769, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4713, 1024) (-11769, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell005 :
    qlt (-11769, 2560) (-23511, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11769, 2560) (-23511, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell006 :
    qlt (-23511, 5120) (-5871, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23511, 5120) (-5871, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell007 :
    qlt (-5871, 1280) (-23457, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5871, 1280) (-23457, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell008 :
    qlt (-23457, 5120) (-2343, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23457, 5120) (-2343, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell009 :
    qlt (-2343, 512) (-23403, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2343, 512) (-23403, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell010 :
    qlt (-23403, 5120) (-1461, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23403, 5120) (-1461, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell011 :
    qlt (-1461, 320) (-23349, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1461, 320) (-23349, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_029_cell012 :
    qlt (-23349, 5120) (-11661, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23349, 5120) (-11661, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-23673, 5120), (-11823, 2560), (-23619, 5120), (-2949, 640),
  (-4713, 1024), (-11769, 2560), (-23511, 5120), (-5871, 1280),
  (-23457, 5120), (-2343, 512), (-23403, 5120), (-1461, 320),
  (-23349, 5120), (-11661, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_029_cell000.1, root088_m3_q6F_zneg_029_cell000.2, root088_m3_q6F_zneg_029_cell001.1, root088_m3_q6F_zneg_029_cell001.2, root088_m3_q6F_zneg_029_cell002.1, root088_m3_q6F_zneg_029_cell002.2, root088_m3_q6F_zneg_029_cell003.1, root088_m3_q6F_zneg_029_cell003.2, root088_m3_q6F_zneg_029_cell004.1, root088_m3_q6F_zneg_029_cell004.2, root088_m3_q6F_zneg_029_cell005.1, root088_m3_q6F_zneg_029_cell005.2, root088_m3_q6F_zneg_029_cell006.1, root088_m3_q6F_zneg_029_cell006.2, root088_m3_q6F_zneg_029_cell007.1, root088_m3_q6F_zneg_029_cell007.2, root088_m3_q6F_zneg_029_cell008.1, root088_m3_q6F_zneg_029_cell008.2, root088_m3_q6F_zneg_029_cell009.1, root088_m3_q6F_zneg_029_cell009.2, root088_m3_q6F_zneg_029_cell010.1, root088_m3_q6F_zneg_029_cell010.2, root088_m3_q6F_zneg_029_cell011.1, root088_m3_q6F_zneg_029_cell011.2, root088_m3_q6F_zneg_029_cell012.1, root088_m3_q6F_zneg_029_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R005

end
