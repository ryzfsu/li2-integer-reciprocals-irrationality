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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R003

open IK

private theorem root088_m3_q6F_zneg_045_cell000 :
    qlt (-18057, 5120) (-1803, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18057, 5120) (-1803, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell001 :
    qlt (-1803, 512) (-18003, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1803, 512) (-18003, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell002 :
    qlt (-18003, 5120) (-2247, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18003, 5120) (-2247, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell003 :
    qlt (-2247, 640) (-17949, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2247, 640) (-17949, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell004 :
    qlt (-17949, 5120) (-8961, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17949, 5120) (-8961, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell005 :
    qlt (-8961, 2560) (-3579, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8961, 2560) (-3579, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell006 :
    qlt (-3579, 1024) (-4467, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3579, 1024) (-4467, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell007 :
    qlt (-4467, 1280) (-17841, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4467, 1280) (-17841, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell008 :
    qlt (-17841, 5120) (-8907, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17841, 5120) (-8907, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell009 :
    qlt (-8907, 2560) (-17787, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8907, 2560) (-17787, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell010 :
    qlt (-17787, 5120) (-111, 32) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17787, 5120) (-111, 32)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell011 :
    qlt (-111, 32) (-17733, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-111, 32) (-17733, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_045_cell012 :
    qlt (-17733, 5120) (-8853, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17733, 5120) (-8853, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-18057, 5120), (-1803, 512), (-18003, 5120), (-2247, 640),
  (-17949, 5120), (-8961, 2560), (-3579, 1024), (-4467, 1280),
  (-17841, 5120), (-8907, 2560), (-17787, 5120), (-111, 32),
  (-17733, 5120), (-8853, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_045_cell000.1, root088_m3_q6F_zneg_045_cell000.2, root088_m3_q6F_zneg_045_cell001.1, root088_m3_q6F_zneg_045_cell001.2, root088_m3_q6F_zneg_045_cell002.1, root088_m3_q6F_zneg_045_cell002.2, root088_m3_q6F_zneg_045_cell003.1, root088_m3_q6F_zneg_045_cell003.2, root088_m3_q6F_zneg_045_cell004.1, root088_m3_q6F_zneg_045_cell004.2, root088_m3_q6F_zneg_045_cell005.1, root088_m3_q6F_zneg_045_cell005.2, root088_m3_q6F_zneg_045_cell006.1, root088_m3_q6F_zneg_045_cell006.2, root088_m3_q6F_zneg_045_cell007.1, root088_m3_q6F_zneg_045_cell007.2, root088_m3_q6F_zneg_045_cell008.1, root088_m3_q6F_zneg_045_cell008.2, root088_m3_q6F_zneg_045_cell009.1, root088_m3_q6F_zneg_045_cell009.2, root088_m3_q6F_zneg_045_cell010.1, root088_m3_q6F_zneg_045_cell010.2, root088_m3_q6F_zneg_045_cell011.1, root088_m3_q6F_zneg_045_cell011.2, root088_m3_q6F_zneg_045_cell012.1, root088_m3_q6F_zneg_045_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R003

end
