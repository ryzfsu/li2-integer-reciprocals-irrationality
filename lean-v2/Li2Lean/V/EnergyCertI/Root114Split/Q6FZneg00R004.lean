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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R004

open IK

private theorem root088_m3_q6F_zneg_004_cell000 :
    qlt (-3045, 512) (-121773, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3045, 512) (-121773, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell001 :
    qlt (-121773, 20480) (-60873, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121773, 20480) (-60873, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell002 :
    qlt (-60873, 10240) (-121719, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60873, 10240) (-121719, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell003 :
    qlt (-121719, 20480) (-30423, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121719, 20480) (-30423, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell004 :
    qlt (-30423, 5120) (-24333, 4096) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30423, 5120) (-24333, 4096)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell005 :
    qlt (-24333, 4096) (-60819, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24333, 4096) (-60819, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell006 :
    qlt (-60819, 10240) (-121611, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60819, 10240) (-121611, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell007 :
    qlt (-121611, 20480) (-7599, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121611, 20480) (-7599, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell008 :
    qlt (-7599, 1280) (-121557, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7599, 1280) (-121557, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell009 :
    qlt (-121557, 20480) (-12153, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121557, 20480) (-12153, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell010 :
    qlt (-12153, 2048) (-121503, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12153, 2048) (-121503, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell011 :
    qlt (-121503, 20480) (-30369, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-121503, 20480) (-30369, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_004_cell012 :
    qlt (-30369, 5120) (-60711, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30369, 5120) (-60711, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-3045, 512), (-121773, 20480), (-60873, 10240), (-121719, 20480),
  (-30423, 5120), (-24333, 4096), (-60819, 10240), (-121611, 20480),
  (-7599, 1280), (-121557, 20480), (-12153, 2048), (-121503, 20480),
  (-30369, 5120), (-60711, 10240)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_004_cell000.1, root088_m3_q6F_zneg_004_cell000.2, root088_m3_q6F_zneg_004_cell001.1, root088_m3_q6F_zneg_004_cell001.2, root088_m3_q6F_zneg_004_cell002.1, root088_m3_q6F_zneg_004_cell002.2, root088_m3_q6F_zneg_004_cell003.1, root088_m3_q6F_zneg_004_cell003.2, root088_m3_q6F_zneg_004_cell004.1, root088_m3_q6F_zneg_004_cell004.2, root088_m3_q6F_zneg_004_cell005.1, root088_m3_q6F_zneg_004_cell005.2, root088_m3_q6F_zneg_004_cell006.1, root088_m3_q6F_zneg_004_cell006.2, root088_m3_q6F_zneg_004_cell007.1, root088_m3_q6F_zneg_004_cell007.2, root088_m3_q6F_zneg_004_cell008.1, root088_m3_q6F_zneg_004_cell008.2, root088_m3_q6F_zneg_004_cell009.1, root088_m3_q6F_zneg_004_cell009.2, root088_m3_q6F_zneg_004_cell010.1, root088_m3_q6F_zneg_004_cell010.2, root088_m3_q6F_zneg_004_cell011.1, root088_m3_q6F_zneg_004_cell011.2, root088_m3_q6F_zneg_004_cell012.1, root088_m3_q6F_zneg_004_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R004

end
