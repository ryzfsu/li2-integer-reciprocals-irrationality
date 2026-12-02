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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo08R005

open IK

private theorem root088_m3_q7F_vlo_061_cell000 :
    qlt (69201, 128000) (1387, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (69201, 128000) (1387, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell001 :
    qlt (1387, 2560) (69499, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (1387, 2560) (69499, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell002 :
    qlt (69499, 128000) (4353, 8000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (69499, 128000) (4353, 8000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell003 :
    qlt (4353, 8000) (69797, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (4353, 8000) (69797, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell004 :
    qlt (69797, 128000) (34973, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (69797, 128000) (34973, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell005 :
    qlt (34973, 64000) (14019, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (34973, 64000) (14019, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell006 :
    qlt (14019, 25600) (17561, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (14019, 25600) (17561, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell007 :
    qlt (17561, 32000) (70393, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (17561, 32000) (70393, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell008 :
    qlt (70393, 128000) (35271, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (70393, 128000) (35271, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_061_cell009 :
    qlt (35271, 64000) (70691, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (35271, 64000) (70691, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (69201, 128000), (1387, 2560), (69499, 128000), (4353, 8000),
  (69797, 128000), (34973, 64000), (14019, 25600), (17561, 32000),
  (70393, 128000), (35271, 64000), (70691, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_061_cell000.1, root088_m3_q7F_vlo_061_cell000.2, root088_m3_q7F_vlo_061_cell001.1, root088_m3_q7F_vlo_061_cell001.2, root088_m3_q7F_vlo_061_cell002.1, root088_m3_q7F_vlo_061_cell002.2, root088_m3_q7F_vlo_061_cell003.1, root088_m3_q7F_vlo_061_cell003.2, root088_m3_q7F_vlo_061_cell004.1, root088_m3_q7F_vlo_061_cell004.2, root088_m3_q7F_vlo_061_cell005.1, root088_m3_q7F_vlo_061_cell005.2, root088_m3_q7F_vlo_061_cell006.1, root088_m3_q7F_vlo_061_cell006.2, root088_m3_q7F_vlo_061_cell007.1, root088_m3_q7F_vlo_061_cell007.2, root088_m3_q7F_vlo_061_cell008.1, root088_m3_q7F_vlo_061_cell008.2, root088_m3_q7F_vlo_061_cell009.1, root088_m3_q7F_vlo_061_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo08R005

end
