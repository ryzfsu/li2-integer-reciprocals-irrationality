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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R005

open IK

private theorem root088_m3_q6F_zneg_053_cell000 :
    qlt (-15249, 5120) (-7611, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15249, 5120) (-7611, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell001 :
    qlt (-7611, 2560) (-3039, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7611, 2560) (-3039, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell002 :
    qlt (-3039, 1024) (-237, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3039, 1024) (-237, 80)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell003 :
    qlt (-237, 80) (-15141, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-237, 80) (-15141, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell004 :
    qlt (-15141, 5120) (-7557, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15141, 5120) (-7557, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell005 :
    qlt (-7557, 2560) (-15087, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7557, 2560) (-15087, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell006 :
    qlt (-15087, 5120) (-753, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15087, 5120) (-753, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell007 :
    qlt (-753, 256) (-15033, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-753, 256) (-15033, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell008 :
    qlt (-15033, 5120) (-7503, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15033, 5120) (-7503, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell009 :
    qlt (-7503, 2560) (-14979, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7503, 2560) (-14979, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell010 :
    qlt (-14979, 5120) (-1869, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14979, 5120) (-1869, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell011 :
    qlt (-1869, 640) (-2985, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1869, 640) (-2985, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_053_cell012 :
    qlt (-2985, 1024) (-7449, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2985, 1024) (-7449, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-15249, 5120), (-7611, 2560), (-3039, 1024), (-237, 80),
  (-15141, 5120), (-7557, 2560), (-15087, 5120), (-753, 256),
  (-15033, 5120), (-7503, 2560), (-14979, 5120), (-1869, 640),
  (-2985, 1024), (-7449, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_053_cell000.1, root088_m3_q6F_zneg_053_cell000.2, root088_m3_q6F_zneg_053_cell001.1, root088_m3_q6F_zneg_053_cell001.2, root088_m3_q6F_zneg_053_cell002.1, root088_m3_q6F_zneg_053_cell002.2, root088_m3_q6F_zneg_053_cell003.1, root088_m3_q6F_zneg_053_cell003.2, root088_m3_q6F_zneg_053_cell004.1, root088_m3_q6F_zneg_053_cell004.2, root088_m3_q6F_zneg_053_cell005.1, root088_m3_q6F_zneg_053_cell005.2, root088_m3_q6F_zneg_053_cell006.1, root088_m3_q6F_zneg_053_cell006.2, root088_m3_q6F_zneg_053_cell007.1, root088_m3_q6F_zneg_053_cell007.2, root088_m3_q6F_zneg_053_cell008.1, root088_m3_q6F_zneg_053_cell008.2, root088_m3_q6F_zneg_053_cell009.1, root088_m3_q6F_zneg_053_cell009.2, root088_m3_q6F_zneg_053_cell010.1, root088_m3_q6F_zneg_053_cell010.2, root088_m3_q6F_zneg_053_cell011.1, root088_m3_q6F_zneg_053_cell011.2, root088_m3_q6F_zneg_053_cell012.1, root088_m3_q6F_zneg_053_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R005

end
