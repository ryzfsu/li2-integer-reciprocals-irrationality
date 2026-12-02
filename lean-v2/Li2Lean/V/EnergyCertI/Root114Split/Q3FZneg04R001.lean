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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R001

open IK

private theorem root088_m3_q3F_zneg_029_cell000 :
    qlt (-2991, 1280) (-747, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2991, 1280) (-747, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell001 :
    qlt (-747, 320) (-597, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-747, 320) (-597, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell002 :
    qlt (-597, 256) (-1491, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-597, 256) (-1491, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell003 :
    qlt (-1491, 640) (-2979, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1491, 640) (-2979, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell004 :
    qlt (-2979, 1280) (-93, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2979, 1280) (-93, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell005 :
    qlt (-93, 40) (-2973, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-93, 40) (-2973, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell006 :
    qlt (-2973, 1280) (-297, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2973, 1280) (-297, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell007 :
    qlt (-297, 128) (-2967, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-297, 128) (-2967, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell008 :
    qlt (-2967, 1280) (-741, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2967, 1280) (-741, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell009 :
    qlt (-741, 320) (-2961, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-741, 320) (-2961, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell010 :
    qlt (-2961, 1280) (-1479, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2961, 1280) (-1479, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_029_cell011 :
    qlt (-1479, 640) (-591, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1479, 640) (-591, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-2991, 1280), (-747, 320), (-597, 256), (-1491, 640),
  (-2979, 1280), (-93, 40), (-2973, 1280), (-297, 128),
  (-2967, 1280), (-741, 320), (-2961, 1280), (-1479, 640),
  (-591, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_029_cell000.1, root088_m3_q3F_zneg_029_cell000.2, root088_m3_q3F_zneg_029_cell001.1, root088_m3_q3F_zneg_029_cell001.2, root088_m3_q3F_zneg_029_cell002.1, root088_m3_q3F_zneg_029_cell002.2, root088_m3_q3F_zneg_029_cell003.1, root088_m3_q3F_zneg_029_cell003.2, root088_m3_q3F_zneg_029_cell004.1, root088_m3_q3F_zneg_029_cell004.2, root088_m3_q3F_zneg_029_cell005.1, root088_m3_q3F_zneg_029_cell005.2, root088_m3_q3F_zneg_029_cell006.1, root088_m3_q3F_zneg_029_cell006.2, root088_m3_q3F_zneg_029_cell007.1, root088_m3_q3F_zneg_029_cell007.2, root088_m3_q3F_zneg_029_cell008.1, root088_m3_q3F_zneg_029_cell008.2, root088_m3_q3F_zneg_029_cell009.1, root088_m3_q3F_zneg_029_cell009.2, root088_m3_q3F_zneg_029_cell010.1, root088_m3_q3F_zneg_029_cell010.2, root088_m3_q3F_zneg_029_cell011.1, root088_m3_q3F_zneg_029_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R001

end
