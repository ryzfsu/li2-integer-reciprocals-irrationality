module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.P0.Q11FrequencyLower.Common

@[expose] public section


namespace Li2Lean.P0.Q11Data

/-! Generated q=11 frequency lower checks.  Each chunk reuses the chained
    endpoint-vector checker; the source table rows are unchanged. -/

open Li2Lean.F_L8
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.CA.Receipt
def q11FrequencyRowsRows009Chunk00 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 0).take 8

theorem q11FrequencyRowsRows009Chunk00_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk00) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk00_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk00) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk00_check

def q11FrequencyRowsRows009Chunk01 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 8).take 8

theorem q11FrequencyRowsRows009Chunk01_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk01) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk01_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk01) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk01_check

def q11FrequencyRowsRows009Chunk02 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 16).take 8

theorem q11FrequencyRowsRows009Chunk02_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk02) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk02_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk02) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk02_check

def q11FrequencyRowsRows009Chunk03 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 24).take 8

theorem q11FrequencyRowsRows009Chunk03_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk03) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk03_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk03) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk03_check

def q11FrequencyRowsRows009Chunk04 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 32).take 8

theorem q11FrequencyRowsRows009Chunk04_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk04) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk04_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk04) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk04_check

def q11FrequencyRowsRows009Chunk05 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 40).take 8

theorem q11FrequencyRowsRows009Chunk05_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk05) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk05_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk05) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk05_check

def q11FrequencyRowsRows009Chunk06 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 48).take 8

theorem q11FrequencyRowsRows009Chunk06_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk06) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk06_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk06) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk06_check

def q11FrequencyRowsRows009Chunk07 : List ReceiptCell :=
  (q11FrequencyRowsRows009.drop 56).take 8

theorem q11FrequencyRowsRows009Chunk07_check :
    q11ShardCheckWeightedTight (q11ChunkRows q11FrequencyRowsRows009Chunk07) = true := by
  decide +kernel

theorem q11FrequencyRowsRows009Chunk07_lower :
    Q11FrequencyCellsLower (q11ChunkCells q11FrequencyRowsRows009Chunk07) :=
  q11ChunkCells_lower_of_check q11FrequencyRowsRows009Chunk07_check

end Li2Lean.P0.Q11Data

end
