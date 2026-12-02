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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R003

open IK

private theorem root088_m3_q6F_vlo_024_cell000 :
    qlt (18243, 128000) (7327, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (18243, 128000) (7327, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell001 :
    qlt (7327, 51200) (2299, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7327, 51200) (2299, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell002 :
    qlt (2299, 16000) (36933, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2299, 16000) (36933, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell003 :
    qlt (36933, 256000) (18541, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (36933, 256000) (18541, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell004 :
    qlt (18541, 128000) (37231, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (18541, 128000) (37231, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell005 :
    qlt (37231, 256000) (1869, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (37231, 256000) (1869, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell006 :
    qlt (1869, 12800) (37529, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1869, 12800) (37529, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell007 :
    qlt (37529, 256000) (18839, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (37529, 256000) (18839, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell008 :
    qlt (18839, 128000) (37827, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (18839, 128000) (37827, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_024_cell009 :
    qlt (37827, 256000) (4747, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (37827, 256000) (4747, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (18243, 128000), (7327, 51200), (2299, 16000), (36933, 256000),
  (18541, 128000), (37231, 256000), (1869, 12800), (37529, 256000),
  (18839, 128000), (37827, 256000), (4747, 32000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_024_cell000.1, root088_m3_q6F_vlo_024_cell000.2, root088_m3_q6F_vlo_024_cell001.1, root088_m3_q6F_vlo_024_cell001.2, root088_m3_q6F_vlo_024_cell002.1, root088_m3_q6F_vlo_024_cell002.2, root088_m3_q6F_vlo_024_cell003.1, root088_m3_q6F_vlo_024_cell003.2, root088_m3_q6F_vlo_024_cell004.1, root088_m3_q6F_vlo_024_cell004.2, root088_m3_q6F_vlo_024_cell005.1, root088_m3_q6F_vlo_024_cell005.2, root088_m3_q6F_vlo_024_cell006.1, root088_m3_q6F_vlo_024_cell006.2, root088_m3_q6F_vlo_024_cell007.1, root088_m3_q6F_vlo_024_cell007.2, root088_m3_q6F_vlo_024_cell008.1, root088_m3_q6F_vlo_024_cell008.2, root088_m3_q6F_vlo_024_cell009.1, root088_m3_q6F_vlo_024_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R003

end
