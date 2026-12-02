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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi01R004

open IK

private theorem root088_m3_q5F_vhi_011_cell000 :
    qlt (439, 640) (879, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (439, 640) (879, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell001 :
    qlt (879, 1280) (11, 16) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (879, 1280) (11, 16)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell002 :
    qlt (11, 16) (881, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (11, 16) (881, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell003 :
    qlt (881, 1280) (441, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (881, 1280) (441, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell004 :
    qlt (441, 640) (883, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (441, 640) (883, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell005 :
    qlt (883, 1280) (221, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (883, 1280) (221, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell006 :
    qlt (221, 320) (177, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (221, 320) (177, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell007 :
    qlt (177, 256) (443, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (177, 256) (443, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell008 :
    qlt (443, 640) (887, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (443, 640) (887, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_011_cell009 :
    qlt (887, 1280) (111, 160) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (887, 1280) (111, 160)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (439, 640), (879, 1280), (11, 16), (881, 1280),
  (441, 640), (883, 1280), (221, 320), (177, 256),
  (443, 640), (887, 1280), (111, 160)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_011_cell000.1, root088_m3_q5F_vhi_011_cell000.2, root088_m3_q5F_vhi_011_cell001.1, root088_m3_q5F_vhi_011_cell001.2, root088_m3_q5F_vhi_011_cell002.1, root088_m3_q5F_vhi_011_cell002.2, root088_m3_q5F_vhi_011_cell003.1, root088_m3_q5F_vhi_011_cell003.2, root088_m3_q5F_vhi_011_cell004.1, root088_m3_q5F_vhi_011_cell004.2, root088_m3_q5F_vhi_011_cell005.1, root088_m3_q5F_vhi_011_cell005.2, root088_m3_q5F_vhi_011_cell006.1, root088_m3_q5F_vhi_011_cell006.2, root088_m3_q5F_vhi_011_cell007.1, root088_m3_q5F_vhi_011_cell007.2, root088_m3_q5F_vhi_011_cell008.1, root088_m3_q5F_vhi_011_cell008.2, root088_m3_q5F_vhi_011_cell009.1, root088_m3_q5F_vhi_011_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi01R004

end
