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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R002

open IK

private theorem root088_m3_q6F_zneg_002_cell000 :
    qlt (-61251, 10240) (-24495, 4096) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-61251, 10240) (-24495, 4096)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell001 :
    qlt (-24495, 4096) (-7653, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24495, 4096) (-7653, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell002 :
    qlt (-7653, 1280) (-122421, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7653, 1280) (-122421, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell003 :
    qlt (-122421, 20480) (-61197, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122421, 20480) (-61197, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell004 :
    qlt (-61197, 10240) (-122367, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-61197, 10240) (-122367, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell005 :
    qlt (-122367, 20480) (-6117, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122367, 20480) (-6117, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell006 :
    qlt (-6117, 1024) (-122313, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6117, 1024) (-122313, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell007 :
    qlt (-122313, 20480) (-61143, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122313, 20480) (-61143, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell008 :
    qlt (-61143, 10240) (-122259, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-61143, 10240) (-122259, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell009 :
    qlt (-122259, 20480) (-15279, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122259, 20480) (-15279, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell010 :
    qlt (-15279, 2560) (-24441, 4096) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15279, 2560) (-24441, 4096)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell011 :
    qlt (-24441, 4096) (-61089, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24441, 4096) (-61089, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_002_cell012 :
    qlt (-61089, 10240) (-122151, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-61089, 10240) (-122151, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-61251, 10240), (-24495, 4096), (-7653, 1280), (-122421, 20480),
  (-61197, 10240), (-122367, 20480), (-6117, 1024), (-122313, 20480),
  (-61143, 10240), (-122259, 20480), (-15279, 2560), (-24441, 4096),
  (-61089, 10240), (-122151, 20480)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_002_cell000.1, root088_m3_q6F_zneg_002_cell000.2, root088_m3_q6F_zneg_002_cell001.1, root088_m3_q6F_zneg_002_cell001.2, root088_m3_q6F_zneg_002_cell002.1, root088_m3_q6F_zneg_002_cell002.2, root088_m3_q6F_zneg_002_cell003.1, root088_m3_q6F_zneg_002_cell003.2, root088_m3_q6F_zneg_002_cell004.1, root088_m3_q6F_zneg_002_cell004.2, root088_m3_q6F_zneg_002_cell005.1, root088_m3_q6F_zneg_002_cell005.2, root088_m3_q6F_zneg_002_cell006.1, root088_m3_q6F_zneg_002_cell006.2, root088_m3_q6F_zneg_002_cell007.1, root088_m3_q6F_zneg_002_cell007.2, root088_m3_q6F_zneg_002_cell008.1, root088_m3_q6F_zneg_002_cell008.2, root088_m3_q6F_zneg_002_cell009.1, root088_m3_q6F_zneg_002_cell009.2, root088_m3_q6F_zneg_002_cell010.1, root088_m3_q6F_zneg_002_cell010.2, root088_m3_q6F_zneg_002_cell011.1, root088_m3_q6F_zneg_002_cell011.2, root088_m3_q6F_zneg_002_cell012.1, root088_m3_q6F_zneg_002_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R002

end
