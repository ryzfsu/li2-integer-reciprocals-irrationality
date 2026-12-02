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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R004

open IK

private theorem root088_m3_q6F_zneg_010_cell000 :
    qlt (-14739, 2560) (-58929, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14739, 2560) (-58929, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell001 :
    qlt (-58929, 10240) (-29451, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58929, 10240) (-29451, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell002 :
    qlt (-29451, 5120) (-11775, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29451, 5120) (-11775, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell003 :
    qlt (-11775, 2048) (-1839, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11775, 2048) (-1839, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell004 :
    qlt (-1839, 320) (-58821, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1839, 320) (-58821, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell005 :
    qlt (-58821, 10240) (-29397, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58821, 10240) (-29397, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell006 :
    qlt (-29397, 5120) (-58767, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29397, 5120) (-58767, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell007 :
    qlt (-58767, 10240) (-2937, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58767, 10240) (-2937, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell008 :
    qlt (-2937, 512) (-58713, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2937, 512) (-58713, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell009 :
    qlt (-58713, 10240) (-29343, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58713, 10240) (-29343, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell010 :
    qlt (-29343, 5120) (-58659, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29343, 5120) (-58659, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell011 :
    qlt (-58659, 10240) (-7329, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58659, 10240) (-7329, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_010_cell012 :
    qlt (-7329, 1280) (-11721, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7329, 1280) (-11721, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-14739, 2560), (-58929, 10240), (-29451, 5120), (-11775, 2048),
  (-1839, 320), (-58821, 10240), (-29397, 5120), (-58767, 10240),
  (-2937, 512), (-58713, 10240), (-29343, 5120), (-58659, 10240),
  (-7329, 1280), (-11721, 2048)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_010_cell000.1, root088_m3_q6F_zneg_010_cell000.2, root088_m3_q6F_zneg_010_cell001.1, root088_m3_q6F_zneg_010_cell001.2, root088_m3_q6F_zneg_010_cell002.1, root088_m3_q6F_zneg_010_cell002.2, root088_m3_q6F_zneg_010_cell003.1, root088_m3_q6F_zneg_010_cell003.2, root088_m3_q6F_zneg_010_cell004.1, root088_m3_q6F_zneg_010_cell004.2, root088_m3_q6F_zneg_010_cell005.1, root088_m3_q6F_zneg_010_cell005.2, root088_m3_q6F_zneg_010_cell006.1, root088_m3_q6F_zneg_010_cell006.2, root088_m3_q6F_zneg_010_cell007.1, root088_m3_q6F_zneg_010_cell007.2, root088_m3_q6F_zneg_010_cell008.1, root088_m3_q6F_zneg_010_cell008.2, root088_m3_q6F_zneg_010_cell009.1, root088_m3_q6F_zneg_010_cell009.2, root088_m3_q6F_zneg_010_cell010.1, root088_m3_q6F_zneg_010_cell010.2, root088_m3_q6F_zneg_010_cell011.1, root088_m3_q6F_zneg_010_cell011.2, root088_m3_q6F_zneg_010_cell012.1, root088_m3_q6F_zneg_010_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R004

end
