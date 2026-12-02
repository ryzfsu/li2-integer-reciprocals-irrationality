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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi03R001

open IK

private theorem root088_m3_q3F_vhi_022_cell000 :
    qlt (247, 320) (989, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (247, 320) (989, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell001 :
    qlt (989, 1280) (99, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (989, 1280) (99, 128)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell002 :
    qlt (99, 128) (991, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (99, 128) (991, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell003 :
    qlt (991, 1280) (31, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (991, 1280) (31, 40)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell004 :
    qlt (31, 40) (993, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (31, 40) (993, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell005 :
    qlt (993, 1280) (497, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (993, 1280) (497, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell006 :
    qlt (497, 640) (199, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (497, 640) (199, 256)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell007 :
    qlt (199, 256) (249, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (199, 256) (249, 320)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell008 :
    qlt (249, 320) (997, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (249, 320) (997, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_022_cell009 :
    qlt (997, 1280) (499, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (997, 1280) (499, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (247, 320), (989, 1280), (99, 128), (991, 1280),
  (31, 40), (993, 1280), (497, 640), (199, 256),
  (249, 320), (997, 1280), (499, 640)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_022_cell000.1, root088_m3_q3F_vhi_022_cell000.2, root088_m3_q3F_vhi_022_cell001.1, root088_m3_q3F_vhi_022_cell001.2, root088_m3_q3F_vhi_022_cell002.1, root088_m3_q3F_vhi_022_cell002.2, root088_m3_q3F_vhi_022_cell003.1, root088_m3_q3F_vhi_022_cell003.2, root088_m3_q3F_vhi_022_cell004.1, root088_m3_q3F_vhi_022_cell004.2, root088_m3_q3F_vhi_022_cell005.1, root088_m3_q3F_vhi_022_cell005.2, root088_m3_q3F_vhi_022_cell006.1, root088_m3_q3F_vhi_022_cell006.2, root088_m3_q3F_vhi_022_cell007.1, root088_m3_q3F_vhi_022_cell007.2, root088_m3_q3F_vhi_022_cell008.1, root088_m3_q3F_vhi_022_cell008.2, root088_m3_q3F_vhi_022_cell009.1, root088_m3_q3F_vhi_022_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi03R001

end
