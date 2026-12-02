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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R005

open IK

private theorem root088_m3_q6F_zneg_059_cell000 :
    qlt (-13143, 5120) (-3279, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13143, 5120) (-3279, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell001 :
    qlt (-3279, 1280) (-13089, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3279, 1280) (-13089, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell002 :
    qlt (-13089, 5120) (-6531, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13089, 5120) (-6531, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell003 :
    qlt (-6531, 2560) (-2607, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6531, 2560) (-2607, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell004 :
    qlt (-2607, 1024) (-813, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2607, 1024) (-813, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell005 :
    qlt (-813, 320) (-12981, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-813, 320) (-12981, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell006 :
    qlt (-12981, 5120) (-6477, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12981, 5120) (-6477, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell007 :
    qlt (-6477, 2560) (-12927, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6477, 2560) (-12927, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell008 :
    qlt (-12927, 5120) (-645, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12927, 5120) (-645, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell009 :
    qlt (-645, 256) (-12873, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-645, 256) (-12873, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell010 :
    qlt (-12873, 5120) (-6423, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12873, 5120) (-6423, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell011 :
    qlt (-6423, 2560) (-12819, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6423, 2560) (-12819, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_059_cell012 :
    qlt (-12819, 5120) (-1599, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12819, 5120) (-1599, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-13143, 5120), (-3279, 1280), (-13089, 5120), (-6531, 2560),
  (-2607, 1024), (-813, 320), (-12981, 5120), (-6477, 2560),
  (-12927, 5120), (-645, 256), (-12873, 5120), (-6423, 2560),
  (-12819, 5120), (-1599, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_059_cell000.1, root088_m3_q6F_zneg_059_cell000.2, root088_m3_q6F_zneg_059_cell001.1, root088_m3_q6F_zneg_059_cell001.2, root088_m3_q6F_zneg_059_cell002.1, root088_m3_q6F_zneg_059_cell002.2, root088_m3_q6F_zneg_059_cell003.1, root088_m3_q6F_zneg_059_cell003.2, root088_m3_q6F_zneg_059_cell004.1, root088_m3_q6F_zneg_059_cell004.2, root088_m3_q6F_zneg_059_cell005.1, root088_m3_q6F_zneg_059_cell005.2, root088_m3_q6F_zneg_059_cell006.1, root088_m3_q6F_zneg_059_cell006.2, root088_m3_q6F_zneg_059_cell007.1, root088_m3_q6F_zneg_059_cell007.2, root088_m3_q6F_zneg_059_cell008.1, root088_m3_q6F_zneg_059_cell008.2, root088_m3_q6F_zneg_059_cell009.1, root088_m3_q6F_zneg_059_cell009.2, root088_m3_q6F_zneg_059_cell010.1, root088_m3_q6F_zneg_059_cell010.2, root088_m3_q6F_zneg_059_cell011.1, root088_m3_q6F_zneg_059_cell011.2, root088_m3_q6F_zneg_059_cell012.1, root088_m3_q6F_zneg_059_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R005

end
