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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi02R006

open IK

private theorem root088_m3_q3F_vhi_020_cell000 :
    qlt (121, 160) (969, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (121, 160) (969, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell001 :
    qlt (969, 1280) (97, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (969, 1280) (97, 128)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell002 :
    qlt (97, 128) (971, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (97, 128) (971, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell003 :
    qlt (971, 1280) (243, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (971, 1280) (243, 320)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell004 :
    qlt (243, 320) (973, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (243, 320) (973, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell005 :
    qlt (973, 1280) (487, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (973, 1280) (487, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell006 :
    qlt (487, 640) (195, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (487, 640) (195, 256)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell007 :
    qlt (195, 256) (61, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (195, 256) (61, 80)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell008 :
    qlt (61, 80) (977, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (61, 80) (977, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_020_cell009 :
    qlt (977, 1280) (489, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (977, 1280) (489, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (121, 160), (969, 1280), (97, 128), (971, 1280),
  (243, 320), (973, 1280), (487, 640), (195, 256),
  (61, 80), (977, 1280), (489, 640)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_020_cell000.1, root088_m3_q3F_vhi_020_cell000.2, root088_m3_q3F_vhi_020_cell001.1, root088_m3_q3F_vhi_020_cell001.2, root088_m3_q3F_vhi_020_cell002.1, root088_m3_q3F_vhi_020_cell002.2, root088_m3_q3F_vhi_020_cell003.1, root088_m3_q3F_vhi_020_cell003.2, root088_m3_q3F_vhi_020_cell004.1, root088_m3_q3F_vhi_020_cell004.2, root088_m3_q3F_vhi_020_cell005.1, root088_m3_q3F_vhi_020_cell005.2, root088_m3_q3F_vhi_020_cell006.1, root088_m3_q3F_vhi_020_cell006.2, root088_m3_q3F_vhi_020_cell007.1, root088_m3_q3F_vhi_020_cell007.2, root088_m3_q3F_vhi_020_cell008.1, root088_m3_q3F_vhi_020_cell008.2, root088_m3_q3F_vhi_020_cell009.1, root088_m3_q3F_vhi_020_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi02R006

end
