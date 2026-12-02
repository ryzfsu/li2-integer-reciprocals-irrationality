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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi08R000

open IK

private theorem root088_m3_q5F_vhi_056_cell000 :
    qlt (2501, 2560) (1251, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2501, 2560) (1251, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell001 :
    qlt (1251, 1280) (2503, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1251, 1280) (2503, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell002 :
    qlt (2503, 2560) (313, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2503, 2560) (313, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell003 :
    qlt (313, 320) (501, 512) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (313, 320) (501, 512)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell004 :
    qlt (501, 512) (1253, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (501, 512) (1253, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell005 :
    qlt (1253, 1280) (2507, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1253, 1280) (2507, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell006 :
    qlt (2507, 2560) (627, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2507, 2560) (627, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell007 :
    qlt (627, 640) (2509, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (627, 640) (2509, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell008 :
    qlt (2509, 2560) (251, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2509, 2560) (251, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_056_cell009 :
    qlt (251, 256) (2511, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (251, 256) (2511, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2501, 2560), (1251, 1280), (2503, 2560), (313, 320),
  (501, 512), (1253, 1280), (2507, 2560), (627, 640),
  (2509, 2560), (251, 256), (2511, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_056_cell000.1, root088_m3_q5F_vhi_056_cell000.2, root088_m3_q5F_vhi_056_cell001.1, root088_m3_q5F_vhi_056_cell001.2, root088_m3_q5F_vhi_056_cell002.1, root088_m3_q5F_vhi_056_cell002.2, root088_m3_q5F_vhi_056_cell003.1, root088_m3_q5F_vhi_056_cell003.2, root088_m3_q5F_vhi_056_cell004.1, root088_m3_q5F_vhi_056_cell004.2, root088_m3_q5F_vhi_056_cell005.1, root088_m3_q5F_vhi_056_cell005.2, root088_m3_q5F_vhi_056_cell006.1, root088_m3_q5F_vhi_056_cell006.2, root088_m3_q5F_vhi_056_cell007.1, root088_m3_q5F_vhi_056_cell007.2, root088_m3_q5F_vhi_056_cell008.1, root088_m3_q5F_vhi_056_cell008.2, root088_m3_q5F_vhi_056_cell009.1, root088_m3_q5F_vhi_056_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi08R000

end
