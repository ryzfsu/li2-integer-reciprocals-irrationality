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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R005

open IK

private theorem root088_m3_q3F_zneg_026_cell000 :
    qlt (-3099, 1280) (-387, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3099, 1280) (-387, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell001 :
    qlt (-387, 160) (-3093, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-387, 160) (-3093, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell002 :
    qlt (-3093, 1280) (-309, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3093, 1280) (-309, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell003 :
    qlt (-309, 128) (-3087, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-309, 128) (-3087, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell004 :
    qlt (-3087, 1280) (-771, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3087, 1280) (-771, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell005 :
    qlt (-771, 320) (-3081, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-771, 320) (-3081, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell006 :
    qlt (-3081, 1280) (-1539, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3081, 1280) (-1539, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell007 :
    qlt (-1539, 640) (-615, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1539, 640) (-615, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell008 :
    qlt (-615, 256) (-12, 5) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-615, 256) (-12, 5)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell009 :
    qlt (-12, 5) (-3069, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-12, 5) (-3069, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell010 :
    qlt (-3069, 1280) (-1533, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3069, 1280) (-1533, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_026_cell011 :
    qlt (-1533, 640) (-3063, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1533, 640) (-3063, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3099, 1280), (-387, 160), (-3093, 1280), (-309, 128),
  (-3087, 1280), (-771, 320), (-3081, 1280), (-1539, 640),
  (-615, 256), (-12, 5), (-3069, 1280), (-1533, 640),
  (-3063, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_026_cell000.1, root088_m3_q3F_zneg_026_cell000.2, root088_m3_q3F_zneg_026_cell001.1, root088_m3_q3F_zneg_026_cell001.2, root088_m3_q3F_zneg_026_cell002.1, root088_m3_q3F_zneg_026_cell002.2, root088_m3_q3F_zneg_026_cell003.1, root088_m3_q3F_zneg_026_cell003.2, root088_m3_q3F_zneg_026_cell004.1, root088_m3_q3F_zneg_026_cell004.2, root088_m3_q3F_zneg_026_cell005.1, root088_m3_q3F_zneg_026_cell005.2, root088_m3_q3F_zneg_026_cell006.1, root088_m3_q3F_zneg_026_cell006.2, root088_m3_q3F_zneg_026_cell007.1, root088_m3_q3F_zneg_026_cell007.2, root088_m3_q3F_zneg_026_cell008.1, root088_m3_q3F_zneg_026_cell008.2, root088_m3_q3F_zneg_026_cell009.1, root088_m3_q3F_zneg_026_cell009.2, root088_m3_q3F_zneg_026_cell010.1, root088_m3_q3F_zneg_026_cell010.2, root088_m3_q3F_zneg_026_cell011.1, root088_m3_q3F_zneg_026_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R005

end
