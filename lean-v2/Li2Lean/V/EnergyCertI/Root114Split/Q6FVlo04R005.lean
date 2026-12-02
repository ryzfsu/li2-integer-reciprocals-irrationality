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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R005

open IK

private theorem root088_m3_q6F_vlo_033_cell000 :
    qlt (26587, 128000) (1671, 8000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (26587, 128000) (1671, 8000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell001 :
    qlt (1671, 8000) (5377, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1671, 8000) (5377, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell002 :
    qlt (5377, 25600) (13517, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (5377, 25600) (13517, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell003 :
    qlt (13517, 64000) (27183, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13517, 64000) (27183, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell004 :
    qlt (27183, 128000) (6833, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (27183, 128000) (6833, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell005 :
    qlt (6833, 32000) (27481, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6833, 32000) (27481, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell006 :
    qlt (27481, 128000) (2763, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (27481, 128000) (2763, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell007 :
    qlt (2763, 12800) (27779, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2763, 12800) (27779, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell008 :
    qlt (27779, 128000) (3491, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (27779, 128000) (3491, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_033_cell009 :
    qlt (3491, 16000) (28077, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3491, 16000) (28077, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (26587, 128000), (1671, 8000), (5377, 25600), (13517, 64000),
  (27183, 128000), (6833, 32000), (27481, 128000), (2763, 12800),
  (27779, 128000), (3491, 16000), (28077, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_033_cell000.1, root088_m3_q6F_vlo_033_cell000.2, root088_m3_q6F_vlo_033_cell001.1, root088_m3_q6F_vlo_033_cell001.2, root088_m3_q6F_vlo_033_cell002.1, root088_m3_q6F_vlo_033_cell002.2, root088_m3_q6F_vlo_033_cell003.1, root088_m3_q6F_vlo_033_cell003.2, root088_m3_q6F_vlo_033_cell004.1, root088_m3_q6F_vlo_033_cell004.2, root088_m3_q6F_vlo_033_cell005.1, root088_m3_q6F_vlo_033_cell005.2, root088_m3_q6F_vlo_033_cell006.1, root088_m3_q6F_vlo_033_cell006.2, root088_m3_q6F_vlo_033_cell007.1, root088_m3_q6F_vlo_033_cell007.2, root088_m3_q6F_vlo_033_cell008.1, root088_m3_q6F_vlo_033_cell008.2, root088_m3_q6F_vlo_033_cell009.1, root088_m3_q6F_vlo_033_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R005

end
