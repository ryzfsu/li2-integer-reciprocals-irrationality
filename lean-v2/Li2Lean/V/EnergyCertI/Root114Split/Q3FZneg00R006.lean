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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R006

open IK

private theorem root088_m3_q3F_zneg_006_cell000 :
    qlt (-753, 256) (-7527, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-753, 256) (-7527, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell001 :
    qlt (-7527, 2560) (-1881, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7527, 2560) (-1881, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell002 :
    qlt (-1881, 640) (-7521, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1881, 640) (-7521, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell003 :
    qlt (-7521, 2560) (-3759, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7521, 2560) (-3759, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell004 :
    qlt (-3759, 1280) (-1503, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3759, 1280) (-1503, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell005 :
    qlt (-1503, 512) (-939, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1503, 512) (-939, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell006 :
    qlt (-939, 320) (-7509, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-939, 320) (-7509, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell007 :
    qlt (-7509, 2560) (-3753, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7509, 2560) (-3753, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell008 :
    qlt (-3753, 1280) (-7503, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3753, 1280) (-7503, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell009 :
    qlt (-7503, 2560) (-375, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7503, 2560) (-375, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell010 :
    qlt (-375, 128) (-7497, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-375, 128) (-7497, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_006_cell011 :
    qlt (-7497, 2560) (-3747, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7497, 2560) (-3747, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-753, 256), (-7527, 2560), (-1881, 640), (-7521, 2560),
  (-3759, 1280), (-1503, 512), (-939, 320), (-7509, 2560),
  (-3753, 1280), (-7503, 2560), (-375, 128), (-7497, 2560),
  (-3747, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_006_cell000.1, root088_m3_q3F_zneg_006_cell000.2, root088_m3_q3F_zneg_006_cell001.1, root088_m3_q3F_zneg_006_cell001.2, root088_m3_q3F_zneg_006_cell002.1, root088_m3_q3F_zneg_006_cell002.2, root088_m3_q3F_zneg_006_cell003.1, root088_m3_q3F_zneg_006_cell003.2, root088_m3_q3F_zneg_006_cell004.1, root088_m3_q3F_zneg_006_cell004.2, root088_m3_q3F_zneg_006_cell005.1, root088_m3_q3F_zneg_006_cell005.2, root088_m3_q3F_zneg_006_cell006.1, root088_m3_q3F_zneg_006_cell006.2, root088_m3_q3F_zneg_006_cell007.1, root088_m3_q3F_zneg_006_cell007.2, root088_m3_q3F_zneg_006_cell008.1, root088_m3_q3F_zneg_006_cell008.2, root088_m3_q3F_zneg_006_cell009.1, root088_m3_q3F_zneg_006_cell009.2, root088_m3_q3F_zneg_006_cell010.1, root088_m3_q3F_zneg_006_cell010.2, root088_m3_q3F_zneg_006_cell011.1, root088_m3_q3F_zneg_006_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R006

end
