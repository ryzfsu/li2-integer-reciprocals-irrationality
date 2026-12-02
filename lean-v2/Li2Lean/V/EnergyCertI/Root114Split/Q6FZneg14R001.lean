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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R001

open IK

private theorem root088_m3_q6F_zneg_085_cell000 :
    qlt (-4017, 5120) (-399, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4017, 5120) (-399, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell001 :
    qlt (-399, 512) (-3963, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-399, 512) (-3963, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell002 :
    qlt (-3963, 5120) (-123, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3963, 5120) (-123, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell003 :
    qlt (-123, 160) (-3909, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-123, 160) (-3909, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell004 :
    qlt (-3909, 5120) (-1941, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3909, 5120) (-1941, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell005 :
    qlt (-1941, 2560) (-771, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1941, 2560) (-771, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell006 :
    qlt (-771, 1024) (-957, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-771, 1024) (-957, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell007 :
    qlt (-957, 1280) (-3801, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-957, 1280) (-3801, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell008 :
    qlt (-3801, 5120) (-1887, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3801, 5120) (-1887, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell009 :
    qlt (-1887, 2560) (-3747, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1887, 2560) (-3747, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell010 :
    qlt (-3747, 5120) (-93, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3747, 5120) (-93, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell011 :
    qlt (-93, 128) (-3693, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-93, 128) (-3693, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_085_cell012 :
    qlt (-3693, 5120) (-1833, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3693, 5120) (-1833, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-4017, 5120), (-399, 512), (-3963, 5120), (-123, 160),
  (-3909, 5120), (-1941, 2560), (-771, 1024), (-957, 1280),
  (-3801, 5120), (-1887, 2560), (-3747, 5120), (-93, 128),
  (-3693, 5120), (-1833, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_085_cell000.1, root088_m3_q6F_zneg_085_cell000.2, root088_m3_q6F_zneg_085_cell001.1, root088_m3_q6F_zneg_085_cell001.2, root088_m3_q6F_zneg_085_cell002.1, root088_m3_q6F_zneg_085_cell002.2, root088_m3_q6F_zneg_085_cell003.1, root088_m3_q6F_zneg_085_cell003.2, root088_m3_q6F_zneg_085_cell004.1, root088_m3_q6F_zneg_085_cell004.2, root088_m3_q6F_zneg_085_cell005.1, root088_m3_q6F_zneg_085_cell005.2, root088_m3_q6F_zneg_085_cell006.1, root088_m3_q6F_zneg_085_cell006.2, root088_m3_q6F_zneg_085_cell007.1, root088_m3_q6F_zneg_085_cell007.2, root088_m3_q6F_zneg_085_cell008.1, root088_m3_q6F_zneg_085_cell008.2, root088_m3_q6F_zneg_085_cell009.1, root088_m3_q6F_zneg_085_cell009.2, root088_m3_q6F_zneg_085_cell010.1, root088_m3_q6F_zneg_085_cell010.2, root088_m3_q6F_zneg_085_cell011.1, root088_m3_q6F_zneg_085_cell011.2, root088_m3_q6F_zneg_085_cell012.1, root088_m3_q6F_zneg_085_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R001

end
