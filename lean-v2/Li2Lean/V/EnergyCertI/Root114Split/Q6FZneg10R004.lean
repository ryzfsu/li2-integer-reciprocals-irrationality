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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg10R004

open IK

private theorem root088_m3_q6F_zneg_064_cell000 :
    qlt (-2847, 1280) (-11361, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2847, 1280) (-11361, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell001 :
    qlt (-11361, 5120) (-5667, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11361, 5120) (-5667, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell002 :
    qlt (-5667, 2560) (-11307, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5667, 2560) (-11307, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell003 :
    qlt (-11307, 5120) (-141, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11307, 5120) (-141, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell004 :
    qlt (-141, 64) (-11253, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-141, 64) (-11253, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell005 :
    qlt (-11253, 5120) (-5613, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11253, 5120) (-5613, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell006 :
    qlt (-5613, 2560) (-11199, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5613, 2560) (-11199, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell007 :
    qlt (-11199, 5120) (-2793, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11199, 5120) (-2793, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell008 :
    qlt (-2793, 1280) (-2229, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2793, 1280) (-2229, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell009 :
    qlt (-2229, 1024) (-5559, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2229, 1024) (-5559, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell010 :
    qlt (-5559, 2560) (-11091, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5559, 2560) (-11091, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell011 :
    qlt (-11091, 5120) (-1383, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11091, 5120) (-1383, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_064_cell012 :
    qlt (-1383, 640) (-11037, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1383, 640) (-11037, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-2847, 1280), (-11361, 5120), (-5667, 2560), (-11307, 5120),
  (-141, 64), (-11253, 5120), (-5613, 2560), (-11199, 5120),
  (-2793, 1280), (-2229, 1024), (-5559, 2560), (-11091, 5120),
  (-1383, 640), (-11037, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_064_cell000.1, root088_m3_q6F_zneg_064_cell000.2, root088_m3_q6F_zneg_064_cell001.1, root088_m3_q6F_zneg_064_cell001.2, root088_m3_q6F_zneg_064_cell002.1, root088_m3_q6F_zneg_064_cell002.2, root088_m3_q6F_zneg_064_cell003.1, root088_m3_q6F_zneg_064_cell003.2, root088_m3_q6F_zneg_064_cell004.1, root088_m3_q6F_zneg_064_cell004.2, root088_m3_q6F_zneg_064_cell005.1, root088_m3_q6F_zneg_064_cell005.2, root088_m3_q6F_zneg_064_cell006.1, root088_m3_q6F_zneg_064_cell006.2, root088_m3_q6F_zneg_064_cell007.1, root088_m3_q6F_zneg_064_cell007.2, root088_m3_q6F_zneg_064_cell008.1, root088_m3_q6F_zneg_064_cell008.2, root088_m3_q6F_zneg_064_cell009.1, root088_m3_q6F_zneg_064_cell009.2, root088_m3_q6F_zneg_064_cell010.1, root088_m3_q6F_zneg_064_cell010.2, root088_m3_q6F_zneg_064_cell011.1, root088_m3_q6F_zneg_064_cell011.2, root088_m3_q6F_zneg_064_cell012.1, root088_m3_q6F_zneg_064_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg10R004

end
