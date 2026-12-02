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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R001

open IK

private theorem root088_m3_q6F_zneg_049_cell000 :
    qlt (-16653, 5120) (-8313, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16653, 5120) (-8313, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell001 :
    qlt (-8313, 2560) (-16599, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8313, 2560) (-16599, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell002 :
    qlt (-16599, 5120) (-4143, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16599, 5120) (-4143, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell003 :
    qlt (-4143, 1280) (-3309, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4143, 1280) (-3309, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell004 :
    qlt (-3309, 1024) (-8259, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3309, 1024) (-8259, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell005 :
    qlt (-8259, 2560) (-16491, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8259, 2560) (-16491, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell006 :
    qlt (-16491, 5120) (-1029, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16491, 5120) (-1029, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell007 :
    qlt (-1029, 320) (-16437, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1029, 320) (-16437, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell008 :
    qlt (-16437, 5120) (-1641, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16437, 5120) (-1641, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell009 :
    qlt (-1641, 512) (-16383, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1641, 512) (-16383, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell010 :
    qlt (-16383, 5120) (-4089, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16383, 5120) (-4089, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell011 :
    qlt (-4089, 1280) (-16329, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4089, 1280) (-16329, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_049_cell012 :
    qlt (-16329, 5120) (-8151, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16329, 5120) (-8151, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-16653, 5120), (-8313, 2560), (-16599, 5120), (-4143, 1280),
  (-3309, 1024), (-8259, 2560), (-16491, 5120), (-1029, 320),
  (-16437, 5120), (-1641, 512), (-16383, 5120), (-4089, 1280),
  (-16329, 5120), (-8151, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_049_cell000.1, root088_m3_q6F_zneg_049_cell000.2, root088_m3_q6F_zneg_049_cell001.1, root088_m3_q6F_zneg_049_cell001.2, root088_m3_q6F_zneg_049_cell002.1, root088_m3_q6F_zneg_049_cell002.2, root088_m3_q6F_zneg_049_cell003.1, root088_m3_q6F_zneg_049_cell003.2, root088_m3_q6F_zneg_049_cell004.1, root088_m3_q6F_zneg_049_cell004.2, root088_m3_q6F_zneg_049_cell005.1, root088_m3_q6F_zneg_049_cell005.2, root088_m3_q6F_zneg_049_cell006.1, root088_m3_q6F_zneg_049_cell006.2, root088_m3_q6F_zneg_049_cell007.1, root088_m3_q6F_zneg_049_cell007.2, root088_m3_q6F_zneg_049_cell008.1, root088_m3_q6F_zneg_049_cell008.2, root088_m3_q6F_zneg_049_cell009.1, root088_m3_q6F_zneg_049_cell009.2, root088_m3_q6F_zneg_049_cell010.1, root088_m3_q6F_zneg_049_cell010.2, root088_m3_q6F_zneg_049_cell011.1, root088_m3_q6F_zneg_049_cell011.2, root088_m3_q6F_zneg_049_cell012.1, root088_m3_q6F_zneg_049_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R001

end
