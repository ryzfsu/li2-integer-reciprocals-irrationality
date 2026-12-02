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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi03R004

open IK

private theorem root088_m3_q7F_vhi_025_cell000 :
    qlt (509, 640) (1019, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (509, 640) (1019, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell001 :
    qlt (1019, 1280) (51, 64) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1019, 1280) (51, 64)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell002 :
    qlt (51, 64) (1021, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (51, 64) (1021, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell003 :
    qlt (1021, 1280) (511, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1021, 1280) (511, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell004 :
    qlt (511, 640) (1023, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (511, 640) (1023, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell005 :
    qlt (1023, 1280) (4, 5) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1023, 1280) (4, 5)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell006 :
    qlt (4, 5) (205, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (4, 5) (205, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell007 :
    qlt (205, 256) (513, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (205, 256) (513, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell008 :
    qlt (513, 640) (1027, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (513, 640) (1027, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_025_cell009 :
    qlt (1027, 1280) (257, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1027, 1280) (257, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (509, 640), (1019, 1280), (51, 64), (1021, 1280),
  (511, 640), (1023, 1280), (4, 5), (205, 256),
  (513, 640), (1027, 1280), (257, 320)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_025_cell000.1, root088_m3_q7F_vhi_025_cell000.2, root088_m3_q7F_vhi_025_cell001.1, root088_m3_q7F_vhi_025_cell001.2, root088_m3_q7F_vhi_025_cell002.1, root088_m3_q7F_vhi_025_cell002.2, root088_m3_q7F_vhi_025_cell003.1, root088_m3_q7F_vhi_025_cell003.2, root088_m3_q7F_vhi_025_cell004.1, root088_m3_q7F_vhi_025_cell004.2, root088_m3_q7F_vhi_025_cell005.1, root088_m3_q7F_vhi_025_cell005.2, root088_m3_q7F_vhi_025_cell006.1, root088_m3_q7F_vhi_025_cell006.2, root088_m3_q7F_vhi_025_cell007.1, root088_m3_q7F_vhi_025_cell007.2, root088_m3_q7F_vhi_025_cell008.1, root088_m3_q7F_vhi_025_cell008.2, root088_m3_q7F_vhi_025_cell009.1, root088_m3_q7F_vhi_025_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi03R004

end
