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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi00R002

open IK

private theorem root088_m3_q6F_vhi_002_cell000 :
    qlt (197, 320) (789, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (197, 320) (789, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell001 :
    qlt (789, 1280) (79, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (789, 1280) (79, 128)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell002 :
    qlt (79, 128) (791, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (79, 128) (791, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell003 :
    qlt (791, 1280) (99, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (791, 1280) (99, 160)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell004 :
    qlt (99, 160) (793, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (99, 160) (793, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell005 :
    qlt (793, 1280) (397, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (793, 1280) (397, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell006 :
    qlt (397, 640) (159, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (397, 640) (159, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell007 :
    qlt (159, 256) (199, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (159, 256) (199, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell008 :
    qlt (199, 320) (797, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (199, 320) (797, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_002_cell009 :
    qlt (797, 1280) (399, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (797, 1280) (399, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (197, 320), (789, 1280), (79, 128), (791, 1280),
  (99, 160), (793, 1280), (397, 640), (159, 256),
  (199, 320), (797, 1280), (399, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_002_cell000.1, root088_m3_q6F_vhi_002_cell000.2, root088_m3_q6F_vhi_002_cell001.1, root088_m3_q6F_vhi_002_cell001.2, root088_m3_q6F_vhi_002_cell002.1, root088_m3_q6F_vhi_002_cell002.2, root088_m3_q6F_vhi_002_cell003.1, root088_m3_q6F_vhi_002_cell003.2, root088_m3_q6F_vhi_002_cell004.1, root088_m3_q6F_vhi_002_cell004.2, root088_m3_q6F_vhi_002_cell005.1, root088_m3_q6F_vhi_002_cell005.2, root088_m3_q6F_vhi_002_cell006.1, root088_m3_q6F_vhi_002_cell006.2, root088_m3_q6F_vhi_002_cell007.1, root088_m3_q6F_vhi_002_cell007.2, root088_m3_q6F_vhi_002_cell008.1, root088_m3_q6F_vhi_002_cell008.2, root088_m3_q6F_vhi_002_cell009.1, root088_m3_q6F_vhi_002_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi00R002

end
