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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi05R006

open IK

private theorem root088_m3_q6F_vhi_041_cell000 :
    qlt (117, 128) (2341, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (117, 128) (2341, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell001 :
    qlt (2341, 2560) (1171, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2341, 2560) (1171, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell002 :
    qlt (1171, 1280) (2343, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1171, 1280) (2343, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell003 :
    qlt (2343, 2560) (293, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2343, 2560) (293, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell004 :
    qlt (293, 320) (469, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (293, 320) (469, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell005 :
    qlt (469, 512) (1173, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (469, 512) (1173, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell006 :
    qlt (1173, 1280) (587, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1173, 1280) (587, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell007 :
    qlt (587, 640) (235, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (587, 640) (235, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell008 :
    qlt (235, 256) (147, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (235, 256) (147, 160)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_041_cell009 :
    qlt (147, 160) (1177, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (147, 160) (1177, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (117, 128), (2341, 2560), (1171, 1280), (2343, 2560),
  (293, 320), (469, 512), (1173, 1280), (587, 640),
  (235, 256), (147, 160), (1177, 1280)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_041_cell000.1, root088_m3_q6F_vhi_041_cell000.2, root088_m3_q6F_vhi_041_cell001.1, root088_m3_q6F_vhi_041_cell001.2, root088_m3_q6F_vhi_041_cell002.1, root088_m3_q6F_vhi_041_cell002.2, root088_m3_q6F_vhi_041_cell003.1, root088_m3_q6F_vhi_041_cell003.2, root088_m3_q6F_vhi_041_cell004.1, root088_m3_q6F_vhi_041_cell004.2, root088_m3_q6F_vhi_041_cell005.1, root088_m3_q6F_vhi_041_cell005.2, root088_m3_q6F_vhi_041_cell006.1, root088_m3_q6F_vhi_041_cell006.2, root088_m3_q6F_vhi_041_cell007.1, root088_m3_q6F_vhi_041_cell007.2, root088_m3_q6F_vhi_041_cell008.1, root088_m3_q6F_vhi_041_cell008.2, root088_m3_q6F_vhi_041_cell009.1, root088_m3_q6F_vhi_041_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi05R006

end
