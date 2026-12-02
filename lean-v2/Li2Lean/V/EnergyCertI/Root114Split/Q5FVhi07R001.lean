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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi07R001

open IK

private theorem root088_m3_q5F_vhi_050_cell000 :
    qlt (2441, 2560) (1221, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2441, 2560) (1221, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell001 :
    qlt (1221, 1280) (2443, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1221, 1280) (2443, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell002 :
    qlt (2443, 2560) (611, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2443, 2560) (611, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell003 :
    qlt (611, 640) (489, 512) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (611, 640) (489, 512)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell004 :
    qlt (489, 512) (1223, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (489, 512) (1223, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell005 :
    qlt (1223, 1280) (2447, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1223, 1280) (2447, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell006 :
    qlt (2447, 2560) (153, 160) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2447, 2560) (153, 160)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell007 :
    qlt (153, 160) (2449, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (153, 160) (2449, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell008 :
    qlt (2449, 2560) (245, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2449, 2560) (245, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_050_cell009 :
    qlt (245, 256) (2451, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (245, 256) (2451, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2441, 2560), (1221, 1280), (2443, 2560), (611, 640),
  (489, 512), (1223, 1280), (2447, 2560), (153, 160),
  (2449, 2560), (245, 256), (2451, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_050_cell000.1, root088_m3_q5F_vhi_050_cell000.2, root088_m3_q5F_vhi_050_cell001.1, root088_m3_q5F_vhi_050_cell001.2, root088_m3_q5F_vhi_050_cell002.1, root088_m3_q5F_vhi_050_cell002.2, root088_m3_q5F_vhi_050_cell003.1, root088_m3_q5F_vhi_050_cell003.2, root088_m3_q5F_vhi_050_cell004.1, root088_m3_q5F_vhi_050_cell004.2, root088_m3_q5F_vhi_050_cell005.1, root088_m3_q5F_vhi_050_cell005.2, root088_m3_q5F_vhi_050_cell006.1, root088_m3_q5F_vhi_050_cell006.2, root088_m3_q5F_vhi_050_cell007.1, root088_m3_q5F_vhi_050_cell007.2, root088_m3_q5F_vhi_050_cell008.1, root088_m3_q5F_vhi_050_cell008.2, root088_m3_q5F_vhi_050_cell009.1, root088_m3_q5F_vhi_050_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi07R001

end
