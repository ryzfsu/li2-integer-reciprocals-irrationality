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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R002

open IK

private theorem root088_m3_q6F_zneg_068_cell000 :
    qlt (-39, 20) (-9957, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-39, 20) (-9957, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell001 :
    qlt (-9957, 5120) (-993, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9957, 5120) (-993, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell002 :
    qlt (-993, 512) (-9903, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-993, 512) (-9903, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell003 :
    qlt (-9903, 5120) (-2469, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9903, 5120) (-2469, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell004 :
    qlt (-2469, 1280) (-9849, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2469, 1280) (-9849, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell005 :
    qlt (-9849, 5120) (-4911, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9849, 5120) (-4911, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell006 :
    qlt (-4911, 2560) (-1959, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4911, 2560) (-1959, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell007 :
    qlt (-1959, 1024) (-1221, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1959, 1024) (-1221, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell008 :
    qlt (-1221, 640) (-9741, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1221, 640) (-9741, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell009 :
    qlt (-9741, 5120) (-4857, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9741, 5120) (-4857, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell010 :
    qlt (-4857, 2560) (-9687, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4857, 2560) (-9687, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell011 :
    qlt (-9687, 5120) (-483, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9687, 5120) (-483, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_068_cell012 :
    qlt (-483, 256) (-9633, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-483, 256) (-9633, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-39, 20), (-9957, 5120), (-993, 512), (-9903, 5120),
  (-2469, 1280), (-9849, 5120), (-4911, 2560), (-1959, 1024),
  (-1221, 640), (-9741, 5120), (-4857, 2560), (-9687, 5120),
  (-483, 256), (-9633, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_068_cell000.1, root088_m3_q6F_zneg_068_cell000.2, root088_m3_q6F_zneg_068_cell001.1, root088_m3_q6F_zneg_068_cell001.2, root088_m3_q6F_zneg_068_cell002.1, root088_m3_q6F_zneg_068_cell002.2, root088_m3_q6F_zneg_068_cell003.1, root088_m3_q6F_zneg_068_cell003.2, root088_m3_q6F_zneg_068_cell004.1, root088_m3_q6F_zneg_068_cell004.2, root088_m3_q6F_zneg_068_cell005.1, root088_m3_q6F_zneg_068_cell005.2, root088_m3_q6F_zneg_068_cell006.1, root088_m3_q6F_zneg_068_cell006.2, root088_m3_q6F_zneg_068_cell007.1, root088_m3_q6F_zneg_068_cell007.2, root088_m3_q6F_zneg_068_cell008.1, root088_m3_q6F_zneg_068_cell008.2, root088_m3_q6F_zneg_068_cell009.1, root088_m3_q6F_zneg_068_cell009.2, root088_m3_q6F_zneg_068_cell010.1, root088_m3_q6F_zneg_068_cell010.2, root088_m3_q6F_zneg_068_cell011.1, root088_m3_q6F_zneg_068_cell011.2, root088_m3_q6F_zneg_068_cell012.1, root088_m3_q6F_zneg_068_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R002

end
