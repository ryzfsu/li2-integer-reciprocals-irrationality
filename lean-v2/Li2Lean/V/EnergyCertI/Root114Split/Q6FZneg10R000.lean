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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg10R000

open IK

private theorem root088_m3_q6F_zneg_060_cell000 :
    qlt (-1599, 640) (-2553, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1599, 640) (-2553, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell001 :
    qlt (-2553, 1024) (-6369, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2553, 1024) (-6369, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell002 :
    qlt (-6369, 2560) (-12711, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6369, 2560) (-12711, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell003 :
    qlt (-12711, 5120) (-3171, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12711, 5120) (-3171, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell004 :
    qlt (-3171, 1280) (-12657, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3171, 1280) (-12657, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell005 :
    qlt (-12657, 5120) (-1263, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12657, 5120) (-1263, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell006 :
    qlt (-1263, 512) (-12603, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1263, 512) (-12603, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell007 :
    qlt (-12603, 5120) (-393, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12603, 5120) (-393, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell008 :
    qlt (-393, 160) (-12549, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-393, 160) (-12549, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell009 :
    qlt (-12549, 5120) (-6261, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12549, 5120) (-6261, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell010 :
    qlt (-6261, 2560) (-2499, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6261, 2560) (-2499, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell011 :
    qlt (-2499, 1024) (-3117, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2499, 1024) (-3117, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_060_cell012 :
    qlt (-3117, 1280) (-12441, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3117, 1280) (-12441, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-1599, 640), (-2553, 1024), (-6369, 2560), (-12711, 5120),
  (-3171, 1280), (-12657, 5120), (-1263, 512), (-12603, 5120),
  (-393, 160), (-12549, 5120), (-6261, 2560), (-2499, 1024),
  (-3117, 1280), (-12441, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_060_cell000.1, root088_m3_q6F_zneg_060_cell000.2, root088_m3_q6F_zneg_060_cell001.1, root088_m3_q6F_zneg_060_cell001.2, root088_m3_q6F_zneg_060_cell002.1, root088_m3_q6F_zneg_060_cell002.2, root088_m3_q6F_zneg_060_cell003.1, root088_m3_q6F_zneg_060_cell003.2, root088_m3_q6F_zneg_060_cell004.1, root088_m3_q6F_zneg_060_cell004.2, root088_m3_q6F_zneg_060_cell005.1, root088_m3_q6F_zneg_060_cell005.2, root088_m3_q6F_zneg_060_cell006.1, root088_m3_q6F_zneg_060_cell006.2, root088_m3_q6F_zneg_060_cell007.1, root088_m3_q6F_zneg_060_cell007.2, root088_m3_q6F_zneg_060_cell008.1, root088_m3_q6F_zneg_060_cell008.2, root088_m3_q6F_zneg_060_cell009.1, root088_m3_q6F_zneg_060_cell009.2, root088_m3_q6F_zneg_060_cell010.1, root088_m3_q6F_zneg_060_cell010.2, root088_m3_q6F_zneg_060_cell011.1, root088_m3_q6F_zneg_060_cell011.2, root088_m3_q6F_zneg_060_cell012.1, root088_m3_q6F_zneg_060_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg10R000

end
