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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R002

open IK

private theorem root088_m3_q3F_zneg_002_cell000 :
    qlt (-957, 320) (-15309, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-957, 320) (-15309, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell001 :
    qlt (-15309, 5120) (-7653, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15309, 5120) (-7653, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell002 :
    qlt (-7653, 2560) (-15303, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7653, 2560) (-15303, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell003 :
    qlt (-15303, 5120) (-765, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15303, 5120) (-765, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell004 :
    qlt (-765, 256) (-15297, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-765, 256) (-15297, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell005 :
    qlt (-15297, 5120) (-7647, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15297, 5120) (-7647, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell006 :
    qlt (-7647, 2560) (-15291, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7647, 2560) (-15291, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell007 :
    qlt (-15291, 5120) (-1911, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15291, 5120) (-1911, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell008 :
    qlt (-1911, 640) (-3057, 1024) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1911, 640) (-3057, 1024)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell009 :
    qlt (-3057, 1024) (-7641, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3057, 1024) (-7641, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell010 :
    qlt (-7641, 2560) (-15279, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7641, 2560) (-15279, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_002_cell011 :
    qlt (-15279, 5120) (-3819, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15279, 5120) (-3819, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-957, 320), (-15309, 5120), (-7653, 2560), (-15303, 5120),
  (-765, 256), (-15297, 5120), (-7647, 2560), (-15291, 5120),
  (-1911, 640), (-3057, 1024), (-7641, 2560), (-15279, 5120),
  (-3819, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_002_cell000.1, root088_m3_q3F_zneg_002_cell000.2, root088_m3_q3F_zneg_002_cell001.1, root088_m3_q3F_zneg_002_cell001.2, root088_m3_q3F_zneg_002_cell002.1, root088_m3_q3F_zneg_002_cell002.2, root088_m3_q3F_zneg_002_cell003.1, root088_m3_q3F_zneg_002_cell003.2, root088_m3_q3F_zneg_002_cell004.1, root088_m3_q3F_zneg_002_cell004.2, root088_m3_q3F_zneg_002_cell005.1, root088_m3_q3F_zneg_002_cell005.2, root088_m3_q3F_zneg_002_cell006.1, root088_m3_q3F_zneg_002_cell006.2, root088_m3_q3F_zneg_002_cell007.1, root088_m3_q3F_zneg_002_cell007.2, root088_m3_q3F_zneg_002_cell008.1, root088_m3_q3F_zneg_002_cell008.2, root088_m3_q3F_zneg_002_cell009.1, root088_m3_q3F_zneg_002_cell009.2, root088_m3_q3F_zneg_002_cell010.1, root088_m3_q3F_zneg_002_cell010.2, root088_m3_q3F_zneg_002_cell011.1, root088_m3_q3F_zneg_002_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R002

end
