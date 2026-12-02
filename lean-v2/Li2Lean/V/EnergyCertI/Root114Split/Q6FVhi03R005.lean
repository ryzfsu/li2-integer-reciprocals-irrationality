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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi03R005

open IK

private theorem root088_m3_q6F_vhi_026_cell000 :
    qlt (257, 320) (1029, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (257, 320) (1029, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell001 :
    qlt (1029, 1280) (103, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1029, 1280) (103, 128)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell002 :
    qlt (103, 128) (1031, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (103, 128) (1031, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell003 :
    qlt (1031, 1280) (129, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1031, 1280) (129, 160)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell004 :
    qlt (129, 160) (1033, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (129, 160) (1033, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell005 :
    qlt (1033, 1280) (517, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1033, 1280) (517, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell006 :
    qlt (517, 640) (207, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (517, 640) (207, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell007 :
    qlt (207, 256) (259, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (207, 256) (259, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell008 :
    qlt (259, 320) (1037, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (259, 320) (1037, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_026_cell009 :
    qlt (1037, 1280) (519, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1037, 1280) (519, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (257, 320), (1029, 1280), (103, 128), (1031, 1280),
  (129, 160), (1033, 1280), (517, 640), (207, 256),
  (259, 320), (1037, 1280), (519, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_026_cell000.1, root088_m3_q6F_vhi_026_cell000.2, root088_m3_q6F_vhi_026_cell001.1, root088_m3_q6F_vhi_026_cell001.2, root088_m3_q6F_vhi_026_cell002.1, root088_m3_q6F_vhi_026_cell002.2, root088_m3_q6F_vhi_026_cell003.1, root088_m3_q6F_vhi_026_cell003.2, root088_m3_q6F_vhi_026_cell004.1, root088_m3_q6F_vhi_026_cell004.2, root088_m3_q6F_vhi_026_cell005.1, root088_m3_q6F_vhi_026_cell005.2, root088_m3_q6F_vhi_026_cell006.1, root088_m3_q6F_vhi_026_cell006.2, root088_m3_q6F_vhi_026_cell007.1, root088_m3_q6F_vhi_026_cell007.2, root088_m3_q6F_vhi_026_cell008.1, root088_m3_q6F_vhi_026_cell008.2, root088_m3_q6F_vhi_026_cell009.1, root088_m3_q6F_vhi_026_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi03R005

end
