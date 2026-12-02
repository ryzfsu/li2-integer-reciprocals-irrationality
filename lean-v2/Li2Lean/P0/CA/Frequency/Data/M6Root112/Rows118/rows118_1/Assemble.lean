/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows118.rows118_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows118.rows118_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows118.rows118_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows118.rows118_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows118_1_layout : (m6_rows118_1_00 ++ (m6_rows118_1_08 ++ (m6_rows118_1_16 ++ (m6_rows118_1_24)))) = rows118_1 := rfl

theorem rows118_1_check : shardCheck rows118_1 = true := by
  change chainCheck rows118_1 (9627 : ℤ) (1280 : ℕ) (endVals (9627 : ℤ) (1280 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (9627 : ℤ) (1280 : ℕ) (endVals (9627 : ℤ) (1280 : ℕ)) = true) m6_rows118_1_layout) (M6Rows118.chainCheck_append m6_rows118_1_00 (m6_rows118_1_08 ++ (m6_rows118_1_16 ++ (m6_rows118_1_24))) (9627 : ℤ) (1280 : ℕ) (endVals (9627 : ℤ) (1280 : ℕ)) m6_rows118_1_00_check (M6Rows118.chainCheck_append m6_rows118_1_08 (m6_rows118_1_16 ++ (m6_rows118_1_24)) (38527 : ℤ) (5120 : ℕ) (endVals (38527 : ℤ) (5120 : ℕ)) m6_rows118_1_08_check (M6Rows118.chainCheck_append m6_rows118_1_16 (m6_rows118_1_24) (19273 : ℤ) (2560 : ℕ) (endVals (19273 : ℤ) (2560 : ℕ)) m6_rows118_1_16_check m6_rows118_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
