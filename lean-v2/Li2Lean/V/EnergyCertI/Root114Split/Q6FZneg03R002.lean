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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg03R002

open IK

private theorem root088_m3_q6F_zneg_020_cell000 :
    qlt (-1677, 320) (-5361, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1677, 320) (-5361, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell001 :
    qlt (-5361, 1024) (-13389, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5361, 1024) (-13389, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell002 :
    qlt (-13389, 2560) (-26751, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13389, 2560) (-26751, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell003 :
    qlt (-26751, 5120) (-6681, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26751, 5120) (-6681, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell004 :
    qlt (-6681, 1280) (-26697, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6681, 1280) (-26697, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell005 :
    qlt (-26697, 5120) (-2667, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26697, 5120) (-2667, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell006 :
    qlt (-2667, 512) (-26643, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2667, 512) (-26643, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell007 :
    qlt (-26643, 5120) (-3327, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26643, 5120) (-3327, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell008 :
    qlt (-3327, 640) (-26589, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3327, 640) (-26589, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell009 :
    qlt (-26589, 5120) (-13281, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26589, 5120) (-13281, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell010 :
    qlt (-13281, 2560) (-5307, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13281, 2560) (-5307, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell011 :
    qlt (-5307, 1024) (-6627, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5307, 1024) (-6627, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_020_cell012 :
    qlt (-6627, 1280) (-26481, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6627, 1280) (-26481, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-1677, 320), (-5361, 1024), (-13389, 2560), (-26751, 5120),
  (-6681, 1280), (-26697, 5120), (-2667, 512), (-26643, 5120),
  (-3327, 640), (-26589, 5120), (-13281, 2560), (-5307, 1024),
  (-6627, 1280), (-26481, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_020_cell000.1, root088_m3_q6F_zneg_020_cell000.2, root088_m3_q6F_zneg_020_cell001.1, root088_m3_q6F_zneg_020_cell001.2, root088_m3_q6F_zneg_020_cell002.1, root088_m3_q6F_zneg_020_cell002.2, root088_m3_q6F_zneg_020_cell003.1, root088_m3_q6F_zneg_020_cell003.2, root088_m3_q6F_zneg_020_cell004.1, root088_m3_q6F_zneg_020_cell004.2, root088_m3_q6F_zneg_020_cell005.1, root088_m3_q6F_zneg_020_cell005.2, root088_m3_q6F_zneg_020_cell006.1, root088_m3_q6F_zneg_020_cell006.2, root088_m3_q6F_zneg_020_cell007.1, root088_m3_q6F_zneg_020_cell007.2, root088_m3_q6F_zneg_020_cell008.1, root088_m3_q6F_zneg_020_cell008.2, root088_m3_q6F_zneg_020_cell009.1, root088_m3_q6F_zneg_020_cell009.2, root088_m3_q6F_zneg_020_cell010.1, root088_m3_q6F_zneg_020_cell010.2, root088_m3_q6F_zneg_020_cell011.1, root088_m3_q6F_zneg_020_cell011.2, root088_m3_q6F_zneg_020_cell012.1, root088_m3_q6F_zneg_020_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg03R002

end
