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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R005

open IK

private theorem root088_m3_q6F_vlo_026_cell000 :
    qlt (19733, 128000) (7923, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (19733, 128000) (7923, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell001 :
    qlt (7923, 51200) (9941, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7923, 51200) (9941, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell002 :
    qlt (9941, 64000) (39913, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (9941, 64000) (39913, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell003 :
    qlt (39913, 256000) (20031, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (39913, 256000) (20031, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell004 :
    qlt (20031, 128000) (40211, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (20031, 128000) (40211, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell005 :
    qlt (40211, 256000) (1009, 6400) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (40211, 256000) (1009, 6400)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell006 :
    qlt (1009, 6400) (40509, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1009, 6400) (40509, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell007 :
    qlt (40509, 256000) (20329, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (40509, 256000) (20329, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell008 :
    qlt (20329, 128000) (40807, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (20329, 128000) (40807, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_026_cell009 :
    qlt (40807, 256000) (10239, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (40807, 256000) (10239, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (19733, 128000), (7923, 51200), (9941, 64000), (39913, 256000),
  (20031, 128000), (40211, 256000), (1009, 6400), (40509, 256000),
  (20329, 128000), (40807, 256000), (10239, 64000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_026_cell000.1, root088_m3_q6F_vlo_026_cell000.2, root088_m3_q6F_vlo_026_cell001.1, root088_m3_q6F_vlo_026_cell001.2, root088_m3_q6F_vlo_026_cell002.1, root088_m3_q6F_vlo_026_cell002.2, root088_m3_q6F_vlo_026_cell003.1, root088_m3_q6F_vlo_026_cell003.2, root088_m3_q6F_vlo_026_cell004.1, root088_m3_q6F_vlo_026_cell004.2, root088_m3_q6F_vlo_026_cell005.1, root088_m3_q6F_vlo_026_cell005.2, root088_m3_q6F_vlo_026_cell006.1, root088_m3_q6F_vlo_026_cell006.2, root088_m3_q6F_vlo_026_cell007.1, root088_m3_q6F_vlo_026_cell007.2, root088_m3_q6F_vlo_026_cell008.1, root088_m3_q6F_vlo_026_cell008.2, root088_m3_q6F_vlo_026_cell009.1, root088_m3_q6F_vlo_026_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R005

end
