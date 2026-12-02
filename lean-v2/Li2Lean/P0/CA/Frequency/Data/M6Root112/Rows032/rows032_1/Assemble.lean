/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows032.rows032_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows032.rows032_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows032.rows032_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows032.rows032_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows032_1_layout : (m6_rows032_1_00 ++ (m6_rows032_1_08 ++ (m6_rows032_1_16 ++ (m6_rows032_1_24)))) = rows032_1 := rfl

theorem rows032_1_check : shardCheck rows032_1 = true := by
  change chainCheck rows032_1 (3091 : ℤ) (1280 : ℕ) (endVals (3091 : ℤ) (1280 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (3091 : ℤ) (1280 : ℕ) (endVals (3091 : ℤ) (1280 : ℕ)) = true) m6_rows032_1_layout) (M6Rows032.chainCheck_append m6_rows032_1_00 (m6_rows032_1_08 ++ (m6_rows032_1_16 ++ (m6_rows032_1_24))) (3091 : ℤ) (1280 : ℕ) (endVals (3091 : ℤ) (1280 : ℕ)) m6_rows032_1_00_check (M6Rows032.chainCheck_append m6_rows032_1_08 (m6_rows032_1_16 ++ (m6_rows032_1_24)) (12383 : ℤ) (5120 : ℕ) (endVals (12383 : ℤ) (5120 : ℕ)) m6_rows032_1_08_check (M6Rows032.chainCheck_append m6_rows032_1_16 (m6_rows032_1_24) (6201 : ℤ) (2560 : ℕ) (endVals (6201 : ℤ) (2560 : ℕ)) m6_rows032_1_16_check m6_rows032_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
