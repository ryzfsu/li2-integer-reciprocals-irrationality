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
public import Li2Lean.P0.Q11FrequencyLower.Common
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Adapter
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C00.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C01.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C02.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C03.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C04.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C05.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C06.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Prefix003D.C07.Assemble

@[expose] public section


namespace Li2Lean.P0.Q11Data

/-! Generated q=11 frequency lower checks.  Each chunk reuses the chained
    endpoint-vector checker; the source table rows are unchanged. -/

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.CA.Receipt
def q11FrequencyRowsRows003ChunkD00 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 192).take 8

namespace PrefixSpine093.Prefix003D.C00
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD00 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C00

theorem q11FrequencyRowsRows003ChunkD00_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD00) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C00.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C00.row093_lower

def q11FrequencyRowsRows003ChunkD01 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 200).take 8

namespace PrefixSpine093.Prefix003D.C01
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD01 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C01

theorem q11FrequencyRowsRows003ChunkD01_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD01) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C01.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C01.row093_lower

def q11FrequencyRowsRows003ChunkD02 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 208).take 8

namespace PrefixSpine093.Prefix003D.C02
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD02 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C02

theorem q11FrequencyRowsRows003ChunkD02_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD02) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C02.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C02.row093_lower

def q11FrequencyRowsRows003ChunkD03 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 216).take 8

namespace PrefixSpine093.Prefix003D.C03
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD03 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C03

theorem q11FrequencyRowsRows003ChunkD03_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD03) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C03.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C03.row093_lower

def q11FrequencyRowsRows003ChunkD04 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 224).take 8

namespace PrefixSpine093.Prefix003D.C04
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD04 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C04

theorem q11FrequencyRowsRows003ChunkD04_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD04) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C04.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C04.row093_lower

def q11FrequencyRowsRows003ChunkD05 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 232).take 8

namespace PrefixSpine093.Prefix003D.C05
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD05 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C05

theorem q11FrequencyRowsRows003ChunkD05_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD05) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C05.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C05.row093_lower

def q11FrequencyRowsRows003ChunkD06 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 240).take 8

namespace PrefixSpine093.Prefix003D.C06
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD06 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C06

theorem q11FrequencyRowsRows003ChunkD06_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD06) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C06.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C06.row093_lower

def q11FrequencyRowsRows003ChunkD07 : List ReceiptCell :=
  (q11FrequencyRowsRows003.drop 248).take 8

namespace PrefixSpine093.Prefix003D.C07
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows003ChunkD07 := by
  decide +kernel
end PrefixSpine093.Prefix003D.C07

theorem q11FrequencyRowsRows003ChunkD07_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows003ChunkD07) := by
  unfold q11ChunkCells
  rw [← PrefixSpine093.Prefix003D.C07.original_rows_eq]
  exact PrefixSpine093.Prefix003D.C07.row093_lower

end Li2Lean.P0.Q11Data

end
