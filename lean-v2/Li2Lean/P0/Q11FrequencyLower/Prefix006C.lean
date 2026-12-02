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
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C00.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C01.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C02.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C03.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C04.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C05.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C06.Assemble
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Prefix006C.C07.Assemble

@[expose] public section


namespace Li2Lean.P0.Q11Data

/-! Generated q=11 frequency lower checks.  Each chunk reuses the chained
    endpoint-vector checker; the source table rows are unchanged. -/

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.CA.Receipt
def q11FrequencyRowsRows006ChunkC00 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 128).take 8

namespace PrefixSpine112.Prefix006C.C00
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC00 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C00

theorem q11FrequencyRowsRows006ChunkC00_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC00) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C00.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C00.row093_lower

def q11FrequencyRowsRows006ChunkC01 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 136).take 8

namespace PrefixSpine112.Prefix006C.C01
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC01 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C01

theorem q11FrequencyRowsRows006ChunkC01_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC01) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C01.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C01.row093_lower

def q11FrequencyRowsRows006ChunkC02 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 144).take 8

namespace PrefixSpine112.Prefix006C.C02
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC02 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C02

theorem q11FrequencyRowsRows006ChunkC02_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC02) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C02.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C02.row093_lower

def q11FrequencyRowsRows006ChunkC03 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 152).take 8

namespace PrefixSpine112.Prefix006C.C03
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC03 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C03

theorem q11FrequencyRowsRows006ChunkC03_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC03) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C03.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C03.row093_lower

def q11FrequencyRowsRows006ChunkC04 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 160).take 8

namespace PrefixSpine112.Prefix006C.C04
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC04 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C04

theorem q11FrequencyRowsRows006ChunkC04_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC04) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C04.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C04.row093_lower

def q11FrequencyRowsRows006ChunkC05 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 168).take 8

namespace PrefixSpine112.Prefix006C.C05
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC05 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C05

theorem q11FrequencyRowsRows006ChunkC05_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC05) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C05.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C05.row093_lower

def q11FrequencyRowsRows006ChunkC06 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 176).take 8

namespace PrefixSpine112.Prefix006C.C06
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC06 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C06

theorem q11FrequencyRowsRows006ChunkC06_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC06) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C06.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C06.row093_lower

def q11FrequencyRowsRows006ChunkC07 : List ReceiptCell :=
  (q11FrequencyRowsRows006.drop 184).take 8

namespace PrefixSpine112.Prefix006C.C07
theorem original_rows_eq : rows093 = q11ChunkRows q11FrequencyRowsRows006ChunkC07 := by
  decide +kernel
end PrefixSpine112.Prefix006C.C07

theorem q11FrequencyRowsRows006ChunkC07_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows006ChunkC07) := by
  unfold q11ChunkCells
  rw [← PrefixSpine112.Prefix006C.C07.original_rows_eq]
  exact PrefixSpine112.Prefix006C.C07.row093_lower

end Li2Lean.P0.Q11Data

end
