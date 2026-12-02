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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R001

open IK

private theorem root088_m3_q3F_zneg_043_cell000 :
    qlt (-261, 160) (-1041, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-261, 160) (-1041, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell001 :
    qlt (-1041, 640) (-519, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1041, 640) (-519, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell002 :
    qlt (-519, 320) (-207, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-519, 320) (-207, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell003 :
    qlt (-207, 128) (-129, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-207, 128) (-129, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell004 :
    qlt (-129, 80) (-1029, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-129, 80) (-1029, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell005 :
    qlt (-1029, 640) (-513, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1029, 640) (-513, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell006 :
    qlt (-513, 320) (-1023, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-513, 320) (-1023, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell007 :
    qlt (-1023, 640) (-51, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1023, 640) (-51, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell008 :
    qlt (-51, 32) (-1017, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-51, 32) (-1017, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell009 :
    qlt (-1017, 640) (-507, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1017, 640) (-507, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell010 :
    qlt (-507, 320) (-1011, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-507, 320) (-1011, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_043_cell011 :
    qlt (-1011, 640) (-63, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1011, 640) (-63, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-261, 160), (-1041, 640), (-519, 320), (-207, 128),
  (-129, 80), (-1029, 640), (-513, 320), (-1023, 640),
  (-51, 32), (-1017, 640), (-507, 320), (-1011, 640),
  (-63, 40)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_043_cell000.1, root088_m3_q3F_zneg_043_cell000.2, root088_m3_q3F_zneg_043_cell001.1, root088_m3_q3F_zneg_043_cell001.2, root088_m3_q3F_zneg_043_cell002.1, root088_m3_q3F_zneg_043_cell002.2, root088_m3_q3F_zneg_043_cell003.1, root088_m3_q3F_zneg_043_cell003.2, root088_m3_q3F_zneg_043_cell004.1, root088_m3_q3F_zneg_043_cell004.2, root088_m3_q3F_zneg_043_cell005.1, root088_m3_q3F_zneg_043_cell005.2, root088_m3_q3F_zneg_043_cell006.1, root088_m3_q3F_zneg_043_cell006.2, root088_m3_q3F_zneg_043_cell007.1, root088_m3_q3F_zneg_043_cell007.2, root088_m3_q3F_zneg_043_cell008.1, root088_m3_q3F_zneg_043_cell008.2, root088_m3_q3F_zneg_043_cell009.1, root088_m3_q3F_zneg_043_cell009.2, root088_m3_q3F_zneg_043_cell010.1, root088_m3_q3F_zneg_043_cell010.2, root088_m3_q3F_zneg_043_cell011.1, root088_m3_q3F_zneg_043_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R001

end
