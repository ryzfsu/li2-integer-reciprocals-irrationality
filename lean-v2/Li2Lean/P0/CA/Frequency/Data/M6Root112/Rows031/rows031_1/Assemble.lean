/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows031.rows031_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows031.rows031_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows031.rows031_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows031.rows031_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows031_1_layout : (m6_rows031_1_00 ++ (m6_rows031_1_08 ++ (m6_rows031_1_16 ++ (m6_rows031_1_24)))) = rows031_1 := rfl

theorem rows031_1_check : shardCheck rows031_1 = true := by
  change chainCheck rows031_1 (603 : ℤ) (256 : ℕ) (endVals (603 : ℤ) (256 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (603 : ℤ) (256 : ℕ) (endVals (603 : ℤ) (256 : ℕ)) = true) m6_rows031_1_layout) (M6Rows031.chainCheck_append m6_rows031_1_00 (m6_rows031_1_08 ++ (m6_rows031_1_16 ++ (m6_rows031_1_24))) (603 : ℤ) (256 : ℕ) (endVals (603 : ℤ) (256 : ℕ)) m6_rows031_1_00_check (M6Rows031.chainCheck_append m6_rows031_1_08 (m6_rows031_1_16 ++ (m6_rows031_1_24)) (12079 : ℤ) (5120 : ℕ) (endVals (12079 : ℤ) (5120 : ℕ)) m6_rows031_1_08_check (M6Rows031.chainCheck_append m6_rows031_1_16 (m6_rows031_1_24) (6049 : ℤ) (2560 : ℕ) (endVals (6049 : ℤ) (2560 : ℕ)) m6_rows031_1_16_check m6_rows031_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
