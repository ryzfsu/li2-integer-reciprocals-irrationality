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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R003

open IK

private theorem root088_m3_q3F_zneg_024_cell000 :
    qlt (-3171, 1280) (-99, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3171, 1280) (-99, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell001 :
    qlt (-99, 40) (-633, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-99, 40) (-633, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell002 :
    qlt (-633, 256) (-1581, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-633, 256) (-1581, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell003 :
    qlt (-1581, 640) (-3159, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1581, 640) (-3159, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell004 :
    qlt (-3159, 1280) (-789, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3159, 1280) (-789, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell005 :
    qlt (-789, 320) (-3153, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-789, 320) (-3153, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell006 :
    qlt (-3153, 1280) (-315, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3153, 1280) (-315, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell007 :
    qlt (-315, 128) (-3147, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-315, 128) (-3147, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell008 :
    qlt (-3147, 1280) (-393, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3147, 1280) (-393, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell009 :
    qlt (-393, 160) (-3141, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-393, 160) (-3141, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell010 :
    qlt (-3141, 1280) (-1569, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3141, 1280) (-1569, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_024_cell011 :
    qlt (-1569, 640) (-627, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1569, 640) (-627, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3171, 1280), (-99, 40), (-633, 256), (-1581, 640),
  (-3159, 1280), (-789, 320), (-3153, 1280), (-315, 128),
  (-3147, 1280), (-393, 160), (-3141, 1280), (-1569, 640),
  (-627, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_024_cell000.1, root088_m3_q3F_zneg_024_cell000.2, root088_m3_q3F_zneg_024_cell001.1, root088_m3_q3F_zneg_024_cell001.2, root088_m3_q3F_zneg_024_cell002.1, root088_m3_q3F_zneg_024_cell002.2, root088_m3_q3F_zneg_024_cell003.1, root088_m3_q3F_zneg_024_cell003.2, root088_m3_q3F_zneg_024_cell004.1, root088_m3_q3F_zneg_024_cell004.2, root088_m3_q3F_zneg_024_cell005.1, root088_m3_q3F_zneg_024_cell005.2, root088_m3_q3F_zneg_024_cell006.1, root088_m3_q3F_zneg_024_cell006.2, root088_m3_q3F_zneg_024_cell007.1, root088_m3_q3F_zneg_024_cell007.2, root088_m3_q3F_zneg_024_cell008.1, root088_m3_q3F_zneg_024_cell008.2, root088_m3_q3F_zneg_024_cell009.1, root088_m3_q3F_zneg_024_cell009.2, root088_m3_q3F_zneg_024_cell010.1, root088_m3_q3F_zneg_024_cell010.2, root088_m3_q3F_zneg_024_cell011.1, root088_m3_q3F_zneg_024_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R003

end
