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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R001

open IK

private theorem root088_m3_q6F_zneg_001_cell000 :
    qlt (-245463, 40960) (-61359, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245463, 40960) (-61359, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell001 :
    qlt (-61359, 10240) (-245409, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-61359, 10240) (-245409, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell002 :
    qlt (-245409, 40960) (-122691, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245409, 40960) (-122691, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell003 :
    qlt (-122691, 20480) (-49071, 8192) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122691, 20480) (-49071, 8192)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell004 :
    qlt (-49071, 8192) (-15333, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-49071, 8192) (-15333, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell005 :
    qlt (-15333, 2560) (-245301, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15333, 2560) (-245301, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell006 :
    qlt (-245301, 40960) (-122637, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245301, 40960) (-122637, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell007 :
    qlt (-122637, 20480) (-245247, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122637, 20480) (-245247, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell008 :
    qlt (-245247, 40960) (-12261, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245247, 40960) (-12261, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell009 :
    qlt (-12261, 2048) (-122583, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12261, 2048) (-122583, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell010 :
    qlt (-122583, 20480) (-30639, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122583, 20480) (-30639, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell011 :
    qlt (-30639, 5120) (-122529, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30639, 5120) (-122529, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_001_cell012 :
    qlt (-122529, 20480) (-61251, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122529, 20480) (-61251, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-245463, 40960), (-61359, 10240), (-245409, 40960), (-122691, 20480),
  (-49071, 8192), (-15333, 2560), (-245301, 40960), (-122637, 20480),
  (-245247, 40960), (-12261, 2048), (-122583, 20480), (-30639, 5120),
  (-122529, 20480), (-61251, 10240)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_001_cell000.1, root088_m3_q6F_zneg_001_cell000.2, root088_m3_q6F_zneg_001_cell001.1, root088_m3_q6F_zneg_001_cell001.2, root088_m3_q6F_zneg_001_cell002.1, root088_m3_q6F_zneg_001_cell002.2, root088_m3_q6F_zneg_001_cell003.1, root088_m3_q6F_zneg_001_cell003.2, root088_m3_q6F_zneg_001_cell004.1, root088_m3_q6F_zneg_001_cell004.2, root088_m3_q6F_zneg_001_cell005.1, root088_m3_q6F_zneg_001_cell005.2, root088_m3_q6F_zneg_001_cell006.1, root088_m3_q6F_zneg_001_cell006.2, root088_m3_q6F_zneg_001_cell007.1, root088_m3_q6F_zneg_001_cell007.2, root088_m3_q6F_zneg_001_cell008.1, root088_m3_q6F_zneg_001_cell008.2, root088_m3_q6F_zneg_001_cell009.1, root088_m3_q6F_zneg_001_cell009.2, root088_m3_q6F_zneg_001_cell010.1, root088_m3_q6F_zneg_001_cell010.2, root088_m3_q6F_zneg_001_cell011.1, root088_m3_q6F_zneg_001_cell011.2, root088_m3_q6F_zneg_001_cell012.1, root088_m3_q6F_zneg_001_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R001

end
