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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R003

open IK

private theorem root088_m3_q6F_zneg_069_cell000 :
    qlt (-9633, 5120) (-4803, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9633, 5120) (-4803, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell001 :
    qlt (-4803, 2560) (-9579, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4803, 2560) (-9579, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell002 :
    qlt (-9579, 5120) (-597, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9579, 5120) (-597, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell003 :
    qlt (-597, 320) (-1905, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-597, 320) (-1905, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell004 :
    qlt (-1905, 1024) (-4749, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1905, 1024) (-4749, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell005 :
    qlt (-4749, 2560) (-9471, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4749, 2560) (-9471, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell006 :
    qlt (-9471, 5120) (-2361, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9471, 5120) (-2361, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell007 :
    qlt (-2361, 1280) (-9417, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2361, 1280) (-9417, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell008 :
    qlt (-9417, 5120) (-939, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9417, 5120) (-939, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell009 :
    qlt (-939, 512) (-9363, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-939, 512) (-9363, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell010 :
    qlt (-9363, 5120) (-1167, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9363, 5120) (-1167, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell011 :
    qlt (-1167, 640) (-9309, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1167, 640) (-9309, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_069_cell012 :
    qlt (-9309, 5120) (-4641, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9309, 5120) (-4641, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-9633, 5120), (-4803, 2560), (-9579, 5120), (-597, 320),
  (-1905, 1024), (-4749, 2560), (-9471, 5120), (-2361, 1280),
  (-9417, 5120), (-939, 512), (-9363, 5120), (-1167, 640),
  (-9309, 5120), (-4641, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_069_cell000.1, root088_m3_q6F_zneg_069_cell000.2, root088_m3_q6F_zneg_069_cell001.1, root088_m3_q6F_zneg_069_cell001.2, root088_m3_q6F_zneg_069_cell002.1, root088_m3_q6F_zneg_069_cell002.2, root088_m3_q6F_zneg_069_cell003.1, root088_m3_q6F_zneg_069_cell003.2, root088_m3_q6F_zneg_069_cell004.1, root088_m3_q6F_zneg_069_cell004.2, root088_m3_q6F_zneg_069_cell005.1, root088_m3_q6F_zneg_069_cell005.2, root088_m3_q6F_zneg_069_cell006.1, root088_m3_q6F_zneg_069_cell006.2, root088_m3_q6F_zneg_069_cell007.1, root088_m3_q6F_zneg_069_cell007.2, root088_m3_q6F_zneg_069_cell008.1, root088_m3_q6F_zneg_069_cell008.2, root088_m3_q6F_zneg_069_cell009.1, root088_m3_q6F_zneg_069_cell009.2, root088_m3_q6F_zneg_069_cell010.1, root088_m3_q6F_zneg_069_cell010.2, root088_m3_q6F_zneg_069_cell011.1, root088_m3_q6F_zneg_069_cell011.2, root088_m3_q6F_zneg_069_cell012.1, root088_m3_q6F_zneg_069_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R003

end
