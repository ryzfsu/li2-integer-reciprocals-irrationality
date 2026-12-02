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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R003

open IK

private theorem root088_m3_q6F_zneg_003_cell000 :
    qlt (-122151, 20480) (-30531, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122151, 20480) (-30531, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell001 :
    qlt (-30531, 5120) (-122097, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30531, 5120) (-122097, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell002 :
    qlt (-122097, 20480) (-12207, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122097, 20480) (-12207, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell003 :
    qlt (-12207, 2048) (-122043, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12207, 2048) (-122043, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell004 :
    qlt (-122043, 20480) (-3813, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122043, 20480) (-3813, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell005 :
    qlt (-3813, 640) (-121989, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3813, 640) (-121989, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell006 :
    qlt (-121989, 20480) (-60981, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121989, 20480) (-60981, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell007 :
    qlt (-60981, 10240) (-24387, 4096) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60981, 10240) (-24387, 4096)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell008 :
    qlt (-24387, 4096) (-30477, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24387, 4096) (-30477, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell009 :
    qlt (-30477, 5120) (-121881, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30477, 5120) (-121881, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell010 :
    qlt (-121881, 20480) (-60927, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121881, 20480) (-60927, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell011 :
    qlt (-60927, 10240) (-121827, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60927, 10240) (-121827, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_003_cell012 :
    qlt (-121827, 20480) (-3045, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121827, 20480) (-3045, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-122151, 20480), (-30531, 5120), (-122097, 20480), (-12207, 2048),
  (-122043, 20480), (-3813, 640), (-121989, 20480), (-60981, 10240),
  (-24387, 4096), (-30477, 5120), (-121881, 20480), (-60927, 10240),
  (-121827, 20480), (-3045, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_003_cell000.1, root088_m3_q6F_zneg_003_cell000.2, root088_m3_q6F_zneg_003_cell001.1, root088_m3_q6F_zneg_003_cell001.2, root088_m3_q6F_zneg_003_cell002.1, root088_m3_q6F_zneg_003_cell002.2, root088_m3_q6F_zneg_003_cell003.1, root088_m3_q6F_zneg_003_cell003.2, root088_m3_q6F_zneg_003_cell004.1, root088_m3_q6F_zneg_003_cell004.2, root088_m3_q6F_zneg_003_cell005.1, root088_m3_q6F_zneg_003_cell005.2, root088_m3_q6F_zneg_003_cell006.1, root088_m3_q6F_zneg_003_cell006.2, root088_m3_q6F_zneg_003_cell007.1, root088_m3_q6F_zneg_003_cell007.2, root088_m3_q6F_zneg_003_cell008.1, root088_m3_q6F_zneg_003_cell008.2, root088_m3_q6F_zneg_003_cell009.1, root088_m3_q6F_zneg_003_cell009.2, root088_m3_q6F_zneg_003_cell010.1, root088_m3_q6F_zneg_003_cell010.2, root088_m3_q6F_zneg_003_cell011.1, root088_m3_q6F_zneg_003_cell011.2, root088_m3_q6F_zneg_003_cell012.1, root088_m3_q6F_zneg_003_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R003

end
