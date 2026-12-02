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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg13R003

open IK

private theorem root088_m3_q6F_zneg_081_cell000 :
    qlt (-5421, 5120) (-2697, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5421, 5120) (-2697, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell001 :
    qlt (-2697, 2560) (-5367, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2697, 2560) (-5367, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell002 :
    qlt (-5367, 5120) (-267, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5367, 5120) (-267, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell003 :
    qlt (-267, 256) (-5313, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-267, 256) (-5313, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell004 :
    qlt (-5313, 5120) (-2643, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5313, 5120) (-2643, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell005 :
    qlt (-2643, 2560) (-5259, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2643, 2560) (-5259, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell006 :
    qlt (-5259, 5120) (-327, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5259, 5120) (-327, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell007 :
    qlt (-327, 320) (-1041, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-327, 320) (-1041, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell008 :
    qlt (-1041, 1024) (-2589, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1041, 1024) (-2589, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell009 :
    qlt (-2589, 2560) (-5151, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2589, 2560) (-5151, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell010 :
    qlt (-5151, 5120) (-1281, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5151, 5120) (-1281, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell011 :
    qlt (-1281, 1280) (-5097, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1281, 1280) (-5097, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_081_cell012 :
    qlt (-5097, 5120) (-507, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5097, 5120) (-507, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-5421, 5120), (-2697, 2560), (-5367, 5120), (-267, 256),
  (-5313, 5120), (-2643, 2560), (-5259, 5120), (-327, 320),
  (-1041, 1024), (-2589, 2560), (-5151, 5120), (-1281, 1280),
  (-5097, 5120), (-507, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_081_cell000.1, root088_m3_q6F_zneg_081_cell000.2, root088_m3_q6F_zneg_081_cell001.1, root088_m3_q6F_zneg_081_cell001.2, root088_m3_q6F_zneg_081_cell002.1, root088_m3_q6F_zneg_081_cell002.2, root088_m3_q6F_zneg_081_cell003.1, root088_m3_q6F_zneg_081_cell003.2, root088_m3_q6F_zneg_081_cell004.1, root088_m3_q6F_zneg_081_cell004.2, root088_m3_q6F_zneg_081_cell005.1, root088_m3_q6F_zneg_081_cell005.2, root088_m3_q6F_zneg_081_cell006.1, root088_m3_q6F_zneg_081_cell006.2, root088_m3_q6F_zneg_081_cell007.1, root088_m3_q6F_zneg_081_cell007.2, root088_m3_q6F_zneg_081_cell008.1, root088_m3_q6F_zneg_081_cell008.2, root088_m3_q6F_zneg_081_cell009.1, root088_m3_q6F_zneg_081_cell009.2, root088_m3_q6F_zneg_081_cell010.1, root088_m3_q6F_zneg_081_cell010.2, root088_m3_q6F_zneg_081_cell011.1, root088_m3_q6F_zneg_081_cell011.2, root088_m3_q6F_zneg_081_cell012.1, root088_m3_q6F_zneg_081_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg13R003

end
