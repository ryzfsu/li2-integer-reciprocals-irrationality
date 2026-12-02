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
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C00.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C01.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C02.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C03.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C04.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C05.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C06.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix010B.C07.Assemble

@[expose] public section


namespace Li2Lean.P0.Q11Data

/-! Generated q=11 frequency lower checks.  Each chunk reuses the chained
    endpoint-vector checker; the source table rows are unchanged. -/

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.CA.Receipt
def q11FrequencyRowsRows010ChunkB00 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 64).take 8

namespace PrefixSpine112.Prefix010B.C00
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB00 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C00

theorem q11FrequencyRowsRows010ChunkB00_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB00) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C00.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C00.row093_lower

def q11FrequencyRowsRows010ChunkB01 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 72).take 8

namespace PrefixSpine112.Prefix010B.C01
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB01 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C01

theorem q11FrequencyRowsRows010ChunkB01_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB01) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C01.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C01.row093_lower

def q11FrequencyRowsRows010ChunkB02 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 80).take 8

namespace PrefixSpine112.Prefix010B.C02
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB02 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C02

theorem q11FrequencyRowsRows010ChunkB02_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB02) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C02.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C02.row093_lower

def q11FrequencyRowsRows010ChunkB03 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 88).take 8

namespace PrefixSpine112.Prefix010B.C03
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB03 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C03

theorem q11FrequencyRowsRows010ChunkB03_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB03) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C03.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C03.row093_lower

def q11FrequencyRowsRows010ChunkB04 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 96).take 8

namespace PrefixSpine112.Prefix010B.C04
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB04 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C04

theorem q11FrequencyRowsRows010ChunkB04_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB04) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C04.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C04.row093_lower

def q11FrequencyRowsRows010ChunkB05 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 104).take 8

namespace PrefixSpine112.Prefix010B.C05
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB05 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C05

theorem q11FrequencyRowsRows010ChunkB05_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB05) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C05.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C05.row093_lower

def q11FrequencyRowsRows010ChunkB06 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 112).take 8

namespace PrefixSpine112.Prefix010B.C06
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB06 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C06

theorem q11FrequencyRowsRows010ChunkB06_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB06) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C06.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C06.row093_lower

def q11FrequencyRowsRows010ChunkB07 : List ReceiptCell :=
  (q11FrequencyRowsRows010.drop 120).take 8

namespace PrefixSpine112.Prefix010B.C07
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows010ChunkB07 := by
  decide +kernel
end PrefixSpine112.Prefix010B.C07

theorem q11FrequencyRowsRows010ChunkB07_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows010ChunkB07) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix010B.C07.original_rows_eq]
  exact PrefixSpine112.Prefix010B.C07.row093_lower

end Li2Lean.P0.Q11Data

end
