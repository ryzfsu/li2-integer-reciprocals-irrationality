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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi06R003

open IK

private theorem root088_m3_q3F_vhi_045_cell000 :
    qlt (2393, 2560) (1197, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2393, 2560) (1197, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell001 :
    qlt (1197, 1280) (479, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1197, 1280) (479, 512)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell002 :
    qlt (479, 512) (599, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (479, 512) (599, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell003 :
    qlt (599, 640) (2397, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (599, 640) (2397, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell004 :
    qlt (2397, 2560) (1199, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2397, 2560) (1199, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell005 :
    qlt (1199, 1280) (2399, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1199, 1280) (2399, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell006 :
    qlt (2399, 2560) (15, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2399, 2560) (15, 16)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell007 :
    qlt (15, 16) (2401, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (15, 16) (2401, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell008 :
    qlt (2401, 2560) (1201, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2401, 2560) (1201, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_045_cell009 :
    qlt (1201, 1280) (2403, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1201, 1280) (2403, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (2393, 2560), (1197, 1280), (479, 512), (599, 640),
  (2397, 2560), (1199, 1280), (2399, 2560), (15, 16),
  (2401, 2560), (1201, 1280), (2403, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_045_cell000.1, root088_m3_q3F_vhi_045_cell000.2, root088_m3_q3F_vhi_045_cell001.1, root088_m3_q3F_vhi_045_cell001.2, root088_m3_q3F_vhi_045_cell002.1, root088_m3_q3F_vhi_045_cell002.2, root088_m3_q3F_vhi_045_cell003.1, root088_m3_q3F_vhi_045_cell003.2, root088_m3_q3F_vhi_045_cell004.1, root088_m3_q3F_vhi_045_cell004.2, root088_m3_q3F_vhi_045_cell005.1, root088_m3_q3F_vhi_045_cell005.2, root088_m3_q3F_vhi_045_cell006.1, root088_m3_q3F_vhi_045_cell006.2, root088_m3_q3F_vhi_045_cell007.1, root088_m3_q3F_vhi_045_cell007.2, root088_m3_q3F_vhi_045_cell008.1, root088_m3_q3F_vhi_045_cell008.2, root088_m3_q3F_vhi_045_cell009.1, root088_m3_q3F_vhi_045_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi06R003

end
