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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo09R000

open IK

private theorem root088_m3_q3F_vlo_063_cell000 :
    qlt (9153, 16000) (73373, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (9153, 16000) (73373, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell001 :
    qlt (73373, 128000) (36761, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (73373, 128000) (36761, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell002 :
    qlt (36761, 64000) (73671, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (36761, 64000) (73671, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell003 :
    qlt (73671, 128000) (3691, 6400) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (73671, 128000) (3691, 6400)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell004 :
    qlt (3691, 6400) (73969, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (3691, 6400) (73969, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell005 :
    qlt (73969, 128000) (37059, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (73969, 128000) (37059, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell006 :
    qlt (37059, 64000) (74267, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (37059, 64000) (74267, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell007 :
    qlt (74267, 128000) (4651, 8000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (74267, 128000) (4651, 8000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell008 :
    qlt (4651, 8000) (14913, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (4651, 8000) (14913, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_063_cell009 :
    qlt (14913, 25600) (37357, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (14913, 25600) (37357, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (9153, 16000), (73373, 128000), (36761, 64000), (73671, 128000),
  (3691, 6400), (73969, 128000), (37059, 64000), (74267, 128000),
  (4651, 8000), (14913, 25600), (37357, 64000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_063_cell000.1, root088_m3_q3F_vlo_063_cell000.2, root088_m3_q3F_vlo_063_cell001.1, root088_m3_q3F_vlo_063_cell001.2, root088_m3_q3F_vlo_063_cell002.1, root088_m3_q3F_vlo_063_cell002.2, root088_m3_q3F_vlo_063_cell003.1, root088_m3_q3F_vlo_063_cell003.2, root088_m3_q3F_vlo_063_cell004.1, root088_m3_q3F_vlo_063_cell004.2, root088_m3_q3F_vlo_063_cell005.1, root088_m3_q3F_vlo_063_cell005.2, root088_m3_q3F_vlo_063_cell006.1, root088_m3_q3F_vlo_063_cell006.2, root088_m3_q3F_vlo_063_cell007.1, root088_m3_q3F_vlo_063_cell007.2, root088_m3_q3F_vlo_063_cell008.1, root088_m3_q3F_vlo_063_cell008.2, root088_m3_q3F_vlo_063_cell009.1, root088_m3_q3F_vlo_063_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo09R000

end
