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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi02R003

open IK

private theorem root088_m3_q6F_vhi_017_cell000 :
    qlt (469, 640) (939, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (469, 640) (939, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell001 :
    qlt (939, 1280) (47, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (939, 1280) (47, 64)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell002 :
    qlt (47, 64) (941, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (47, 64) (941, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell003 :
    qlt (941, 1280) (471, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (941, 1280) (471, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell004 :
    qlt (471, 640) (943, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (471, 640) (943, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell005 :
    qlt (943, 1280) (59, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (943, 1280) (59, 80)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell006 :
    qlt (59, 80) (189, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (59, 80) (189, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell007 :
    qlt (189, 256) (473, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (189, 256) (473, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell008 :
    qlt (473, 640) (947, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (473, 640) (947, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_017_cell009 :
    qlt (947, 1280) (237, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (947, 1280) (237, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (469, 640), (939, 1280), (47, 64), (941, 1280),
  (471, 640), (943, 1280), (59, 80), (189, 256),
  (473, 640), (947, 1280), (237, 320)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_017_cell000.1, root088_m3_q6F_vhi_017_cell000.2, root088_m3_q6F_vhi_017_cell001.1, root088_m3_q6F_vhi_017_cell001.2, root088_m3_q6F_vhi_017_cell002.1, root088_m3_q6F_vhi_017_cell002.2, root088_m3_q6F_vhi_017_cell003.1, root088_m3_q6F_vhi_017_cell003.2, root088_m3_q6F_vhi_017_cell004.1, root088_m3_q6F_vhi_017_cell004.2, root088_m3_q6F_vhi_017_cell005.1, root088_m3_q6F_vhi_017_cell005.2, root088_m3_q6F_vhi_017_cell006.1, root088_m3_q6F_vhi_017_cell006.2, root088_m3_q6F_vhi_017_cell007.1, root088_m3_q6F_vhi_017_cell007.2, root088_m3_q6F_vhi_017_cell008.1, root088_m3_q6F_vhi_017_cell008.2, root088_m3_q6F_vhi_017_cell009.1, root088_m3_q6F_vhi_017_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi02R003

end
