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
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Adapter
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C00.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C01.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C02.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C03.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C04.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C05.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C06.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix007.C07.Assemble

@[expose] public section


namespace Li2Lean.P0.Q11Data

/-! Generated q=11 frequency lower checks.  Each chunk reuses the chained
    endpoint-vector checker; the source table rows are unchanged. -/

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.CA.Receipt
def q11FrequencyRowsRows007Chunk00 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 0).take 8

namespace PrefixSpine112.Prefix007.C00
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk00 := by
  decide +kernel
end PrefixSpine112.Prefix007.C00

theorem q11FrequencyRowsRows007Chunk00_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk00) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C00.original_rows_eq]
  exact PrefixSpine112.Prefix007.C00.row093_lower

def q11FrequencyRowsRows007Chunk01 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 8).take 8

namespace PrefixSpine112.Prefix007.C01
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk01 := by
  decide +kernel
end PrefixSpine112.Prefix007.C01

theorem q11FrequencyRowsRows007Chunk01_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk01) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C01.original_rows_eq]
  exact PrefixSpine112.Prefix007.C01.row093_lower

def q11FrequencyRowsRows007Chunk02 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 16).take 8

namespace PrefixSpine112.Prefix007.C02
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk02 := by
  decide +kernel
end PrefixSpine112.Prefix007.C02

theorem q11FrequencyRowsRows007Chunk02_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk02) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C02.original_rows_eq]
  exact PrefixSpine112.Prefix007.C02.row093_lower

def q11FrequencyRowsRows007Chunk03 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 24).take 8

namespace PrefixSpine112.Prefix007.C03
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk03 := by
  decide +kernel
end PrefixSpine112.Prefix007.C03

theorem q11FrequencyRowsRows007Chunk03_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk03) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C03.original_rows_eq]
  exact PrefixSpine112.Prefix007.C03.row093_lower

def q11FrequencyRowsRows007Chunk04 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 32).take 8

namespace PrefixSpine112.Prefix007.C04
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk04 := by
  decide +kernel
end PrefixSpine112.Prefix007.C04

theorem q11FrequencyRowsRows007Chunk04_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk04) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C04.original_rows_eq]
  exact PrefixSpine112.Prefix007.C04.row093_lower

def q11FrequencyRowsRows007Chunk05 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 40).take 8

namespace PrefixSpine112.Prefix007.C05
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk05 := by
  decide +kernel
end PrefixSpine112.Prefix007.C05

theorem q11FrequencyRowsRows007Chunk05_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk05) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C05.original_rows_eq]
  exact PrefixSpine112.Prefix007.C05.row093_lower

def q11FrequencyRowsRows007Chunk06 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 48).take 8

namespace PrefixSpine112.Prefix007.C06
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk06 := by
  decide +kernel
end PrefixSpine112.Prefix007.C06

theorem q11FrequencyRowsRows007Chunk06_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk06) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C06.original_rows_eq]
  exact PrefixSpine112.Prefix007.C06.row093_lower

def q11FrequencyRowsRows007Chunk07 : List ReceiptCell :=
  (q11FrequencyRowsRows007.drop 56).take 8

namespace PrefixSpine112.Prefix007.C07
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows007Chunk07 := by
  decide +kernel
end PrefixSpine112.Prefix007.C07

theorem q11FrequencyRowsRows007Chunk07_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows007Chunk07) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix007.C07.original_rows_eq]
  exact PrefixSpine112.Prefix007.C07.row093_lower

end Li2Lean.P0.Q11Data

end
