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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi08R001

open IK

private theorem root088_m3_q6F_vhi_057_cell000 :
    qlt (501, 512) (1253, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (501, 512) (1253, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell001 :
    qlt (1253, 1280) (2507, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1253, 1280) (2507, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell002 :
    qlt (2507, 2560) (627, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2507, 2560) (627, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell003 :
    qlt (627, 640) (2509, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (627, 640) (2509, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell004 :
    qlt (2509, 2560) (251, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2509, 2560) (251, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell005 :
    qlt (251, 256) (5021, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (251, 256) (5021, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell006 :
    qlt (5021, 5120) (2511, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (5021, 5120) (2511, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell007 :
    qlt (2511, 2560) (5023, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2511, 2560) (5023, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell008 :
    qlt (5023, 5120) (157, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (5023, 5120) (157, 160)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_057_cell009 :
    qlt (157, 160) (1005, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (157, 160) (1005, 1024)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (501, 512), (1253, 1280), (2507, 2560), (627, 640),
  (2509, 2560), (251, 256), (5021, 5120), (2511, 2560),
  (5023, 5120), (157, 160), (1005, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_057_cell000.1, root088_m3_q6F_vhi_057_cell000.2, root088_m3_q6F_vhi_057_cell001.1, root088_m3_q6F_vhi_057_cell001.2, root088_m3_q6F_vhi_057_cell002.1, root088_m3_q6F_vhi_057_cell002.2, root088_m3_q6F_vhi_057_cell003.1, root088_m3_q6F_vhi_057_cell003.2, root088_m3_q6F_vhi_057_cell004.1, root088_m3_q6F_vhi_057_cell004.2, root088_m3_q6F_vhi_057_cell005.1, root088_m3_q6F_vhi_057_cell005.2, root088_m3_q6F_vhi_057_cell006.1, root088_m3_q6F_vhi_057_cell006.2, root088_m3_q6F_vhi_057_cell007.1, root088_m3_q6F_vhi_057_cell007.2, root088_m3_q6F_vhi_057_cell008.1, root088_m3_q6F_vhi_057_cell008.2, root088_m3_q6F_vhi_057_cell009.1, root088_m3_q6F_vhi_057_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi08R001

end
