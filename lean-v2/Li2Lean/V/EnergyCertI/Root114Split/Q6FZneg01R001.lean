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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R001

open IK

private theorem root088_m3_q6F_zneg_007_cell000 :
    qlt (-60009, 10240) (-29991, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60009, 10240) (-29991, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell001 :
    qlt (-29991, 5120) (-11991, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29991, 5120) (-11991, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell002 :
    qlt (-11991, 2048) (-7491, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11991, 2048) (-7491, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell003 :
    qlt (-7491, 1280) (-59901, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7491, 1280) (-59901, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell004 :
    qlt (-59901, 10240) (-29937, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59901, 10240) (-29937, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell005 :
    qlt (-29937, 5120) (-59847, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29937, 5120) (-59847, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell006 :
    qlt (-59847, 10240) (-2991, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59847, 10240) (-2991, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell007 :
    qlt (-2991, 512) (-59793, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2991, 512) (-59793, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell008 :
    qlt (-59793, 10240) (-29883, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59793, 10240) (-29883, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell009 :
    qlt (-29883, 5120) (-59739, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29883, 5120) (-59739, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell010 :
    qlt (-59739, 10240) (-933, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59739, 10240) (-933, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell011 :
    qlt (-933, 160) (-11937, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-933, 160) (-11937, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_007_cell012 :
    qlt (-11937, 2048) (-29829, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11937, 2048) (-29829, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-60009, 10240), (-29991, 5120), (-11991, 2048), (-7491, 1280),
  (-59901, 10240), (-29937, 5120), (-59847, 10240), (-2991, 512),
  (-59793, 10240), (-29883, 5120), (-59739, 10240), (-933, 160),
  (-11937, 2048), (-29829, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_007_cell000.1, root088_m3_q6F_zneg_007_cell000.2, root088_m3_q6F_zneg_007_cell001.1, root088_m3_q6F_zneg_007_cell001.2, root088_m3_q6F_zneg_007_cell002.1, root088_m3_q6F_zneg_007_cell002.2, root088_m3_q6F_zneg_007_cell003.1, root088_m3_q6F_zneg_007_cell003.2, root088_m3_q6F_zneg_007_cell004.1, root088_m3_q6F_zneg_007_cell004.2, root088_m3_q6F_zneg_007_cell005.1, root088_m3_q6F_zneg_007_cell005.2, root088_m3_q6F_zneg_007_cell006.1, root088_m3_q6F_zneg_007_cell006.2, root088_m3_q6F_zneg_007_cell007.1, root088_m3_q6F_zneg_007_cell007.2, root088_m3_q6F_zneg_007_cell008.1, root088_m3_q6F_zneg_007_cell008.2, root088_m3_q6F_zneg_007_cell009.1, root088_m3_q6F_zneg_007_cell009.2, root088_m3_q6F_zneg_007_cell010.1, root088_m3_q6F_zneg_007_cell010.2, root088_m3_q6F_zneg_007_cell011.1, root088_m3_q6F_zneg_007_cell011.2, root088_m3_q6F_zneg_007_cell012.1, root088_m3_q6F_zneg_007_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R001

end
