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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R000

open IK

private theorem root088_m3_q6F_zneg_024_cell000 :
    qlt (-6357, 1280) (-25401, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6357, 1280) (-25401, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell001 :
    qlt (-25401, 5120) (-12687, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25401, 5120) (-12687, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell002 :
    qlt (-12687, 2560) (-25347, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12687, 2560) (-25347, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell003 :
    qlt (-25347, 5120) (-633, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25347, 5120) (-633, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell004 :
    qlt (-633, 128) (-25293, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-633, 128) (-25293, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell005 :
    qlt (-25293, 5120) (-12633, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25293, 5120) (-12633, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell006 :
    qlt (-12633, 2560) (-25239, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12633, 2560) (-25239, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell007 :
    qlt (-25239, 5120) (-6303, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25239, 5120) (-6303, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell008 :
    qlt (-6303, 1280) (-5037, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6303, 1280) (-5037, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell009 :
    qlt (-5037, 1024) (-12579, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5037, 1024) (-12579, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell010 :
    qlt (-12579, 2560) (-25131, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12579, 2560) (-25131, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell011 :
    qlt (-25131, 5120) (-1569, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25131, 5120) (-1569, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_024_cell012 :
    qlt (-1569, 320) (-25077, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1569, 320) (-25077, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-6357, 1280), (-25401, 5120), (-12687, 2560), (-25347, 5120),
  (-633, 128), (-25293, 5120), (-12633, 2560), (-25239, 5120),
  (-6303, 1280), (-5037, 1024), (-12579, 2560), (-25131, 5120),
  (-1569, 320), (-25077, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_024_cell000.1, root088_m3_q6F_zneg_024_cell000.2, root088_m3_q6F_zneg_024_cell001.1, root088_m3_q6F_zneg_024_cell001.2, root088_m3_q6F_zneg_024_cell002.1, root088_m3_q6F_zneg_024_cell002.2, root088_m3_q6F_zneg_024_cell003.1, root088_m3_q6F_zneg_024_cell003.2, root088_m3_q6F_zneg_024_cell004.1, root088_m3_q6F_zneg_024_cell004.2, root088_m3_q6F_zneg_024_cell005.1, root088_m3_q6F_zneg_024_cell005.2, root088_m3_q6F_zneg_024_cell006.1, root088_m3_q6F_zneg_024_cell006.2, root088_m3_q6F_zneg_024_cell007.1, root088_m3_q6F_zneg_024_cell007.2, root088_m3_q6F_zneg_024_cell008.1, root088_m3_q6F_zneg_024_cell008.2, root088_m3_q6F_zneg_024_cell009.1, root088_m3_q6F_zneg_024_cell009.2, root088_m3_q6F_zneg_024_cell010.1, root088_m3_q6F_zneg_024_cell010.2, root088_m3_q6F_zneg_024_cell011.1, root088_m3_q6F_zneg_024_cell011.2, root088_m3_q6F_zneg_024_cell012.1, root088_m3_q6F_zneg_024_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R000

end
