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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi08R001

open IK

private theorem root088_m3_q3F_vhi_057_cell000 :
    qlt (1005, 1024) (2513, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1005, 1024) (2513, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell001 :
    qlt (2513, 2560) (5027, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2513, 2560) (5027, 5120)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell002 :
    qlt (5027, 5120) (1257, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (5027, 5120) (1257, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell003 :
    qlt (1257, 1280) (503, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1257, 1280) (503, 512)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell004 :
    qlt (503, 512) (629, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (503, 512) (629, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell005 :
    qlt (629, 640) (2517, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (629, 640) (2517, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell006 :
    qlt (2517, 2560) (1259, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2517, 2560) (1259, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell007 :
    qlt (1259, 1280) (2519, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1259, 1280) (2519, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell008 :
    qlt (2519, 2560) (63, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2519, 2560) (63, 64)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_057_cell009 :
    qlt (63, 64) (2521, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (63, 64) (2521, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (1005, 1024), (2513, 2560), (5027, 5120), (1257, 1280),
  (503, 512), (629, 640), (2517, 2560), (1259, 1280),
  (2519, 2560), (63, 64), (2521, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_057_cell000.1, root088_m3_q3F_vhi_057_cell000.2, root088_m3_q3F_vhi_057_cell001.1, root088_m3_q3F_vhi_057_cell001.2, root088_m3_q3F_vhi_057_cell002.1, root088_m3_q3F_vhi_057_cell002.2, root088_m3_q3F_vhi_057_cell003.1, root088_m3_q3F_vhi_057_cell003.2, root088_m3_q3F_vhi_057_cell004.1, root088_m3_q3F_vhi_057_cell004.2, root088_m3_q3F_vhi_057_cell005.1, root088_m3_q3F_vhi_057_cell005.2, root088_m3_q3F_vhi_057_cell006.1, root088_m3_q3F_vhi_057_cell006.2, root088_m3_q3F_vhi_057_cell007.1, root088_m3_q3F_vhi_057_cell007.2, root088_m3_q3F_vhi_057_cell008.1, root088_m3_q3F_vhi_057_cell008.2, root088_m3_q3F_vhi_057_cell009.1, root088_m3_q3F_vhi_057_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi08R001

end
