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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R000

open IK

private theorem root088_m3_q6F_zneg_000_cell000 :
    qlt (-6, 1) (-491493, 81920) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6, 1) (-491493, 81920)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell001 :
    qlt (-491493, 81920) (-245733, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-491493, 81920) (-245733, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell002 :
    qlt (-245733, 40960) (-491439, 81920) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245733, 40960) (-491439, 81920)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell003 :
    qlt (-491439, 81920) (-122853, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-491439, 81920) (-122853, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell004 :
    qlt (-122853, 20480) (-245679, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122853, 20480) (-245679, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell005 :
    qlt (-245679, 40960) (-61413, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245679, 40960) (-61413, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell006 :
    qlt (-61413, 10240) (-49125, 8192) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-61413, 10240) (-49125, 8192)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell007 :
    qlt (-49125, 8192) (-122799, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-49125, 8192) (-122799, 20480)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell008 :
    qlt (-122799, 20480) (-245571, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-122799, 20480) (-245571, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell009 :
    qlt (-245571, 40960) (-30693, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245571, 40960) (-30693, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell010 :
    qlt (-30693, 5120) (-245517, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30693, 5120) (-245517, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell011 :
    qlt (-245517, 40960) (-24549, 4096) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-245517, 40960) (-24549, 4096)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_000_cell012 :
    qlt (-24549, 4096) (-245463, 40960) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24549, 4096) (-245463, 40960)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-6, 1), (-491493, 81920), (-245733, 40960), (-491439, 81920),
  (-122853, 20480), (-245679, 40960), (-61413, 10240), (-49125, 8192),
  (-122799, 20480), (-245571, 40960), (-30693, 5120), (-245517, 40960),
  (-24549, 4096), (-245463, 40960)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_000_cell000.1, root088_m3_q6F_zneg_000_cell000.2, root088_m3_q6F_zneg_000_cell001.1, root088_m3_q6F_zneg_000_cell001.2, root088_m3_q6F_zneg_000_cell002.1, root088_m3_q6F_zneg_000_cell002.2, root088_m3_q6F_zneg_000_cell003.1, root088_m3_q6F_zneg_000_cell003.2, root088_m3_q6F_zneg_000_cell004.1, root088_m3_q6F_zneg_000_cell004.2, root088_m3_q6F_zneg_000_cell005.1, root088_m3_q6F_zneg_000_cell005.2, root088_m3_q6F_zneg_000_cell006.1, root088_m3_q6F_zneg_000_cell006.2, root088_m3_q6F_zneg_000_cell007.1, root088_m3_q6F_zneg_000_cell007.2, root088_m3_q6F_zneg_000_cell008.1, root088_m3_q6F_zneg_000_cell008.2, root088_m3_q6F_zneg_000_cell009.1, root088_m3_q6F_zneg_000_cell009.2, root088_m3_q6F_zneg_000_cell010.1, root088_m3_q6F_zneg_000_cell010.2, root088_m3_q6F_zneg_000_cell011.1, root088_m3_q6F_zneg_000_cell011.2, root088_m3_q6F_zneg_000_cell012.1, root088_m3_q6F_zneg_000_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R000

end
