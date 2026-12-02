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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi02R000

open IK

private theorem root088_m3_q6F_vhi_014_cell000 :
    qlt (227, 320) (909, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (227, 320) (909, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell001 :
    qlt (909, 1280) (91, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (909, 1280) (91, 128)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell002 :
    qlt (91, 128) (911, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (91, 128) (911, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell003 :
    qlt (911, 1280) (57, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (911, 1280) (57, 80)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell004 :
    qlt (57, 80) (913, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (57, 80) (913, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell005 :
    qlt (913, 1280) (457, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (913, 1280) (457, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell006 :
    qlt (457, 640) (183, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (457, 640) (183, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell007 :
    qlt (183, 256) (229, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (183, 256) (229, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell008 :
    qlt (229, 320) (917, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (229, 320) (917, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_014_cell009 :
    qlt (917, 1280) (459, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (917, 1280) (459, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (227, 320), (909, 1280), (91, 128), (911, 1280),
  (57, 80), (913, 1280), (457, 640), (183, 256),
  (229, 320), (917, 1280), (459, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_014_cell000.1, root088_m3_q6F_vhi_014_cell000.2, root088_m3_q6F_vhi_014_cell001.1, root088_m3_q6F_vhi_014_cell001.2, root088_m3_q6F_vhi_014_cell002.1, root088_m3_q6F_vhi_014_cell002.2, root088_m3_q6F_vhi_014_cell003.1, root088_m3_q6F_vhi_014_cell003.2, root088_m3_q6F_vhi_014_cell004.1, root088_m3_q6F_vhi_014_cell004.2, root088_m3_q6F_vhi_014_cell005.1, root088_m3_q6F_vhi_014_cell005.2, root088_m3_q6F_vhi_014_cell006.1, root088_m3_q6F_vhi_014_cell006.2, root088_m3_q6F_vhi_014_cell007.1, root088_m3_q6F_vhi_014_cell007.2, root088_m3_q6F_vhi_014_cell008.1, root088_m3_q6F_vhi_014_cell008.2, root088_m3_q6F_vhi_014_cell009.1, root088_m3_q6F_vhi_014_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi02R000

end
