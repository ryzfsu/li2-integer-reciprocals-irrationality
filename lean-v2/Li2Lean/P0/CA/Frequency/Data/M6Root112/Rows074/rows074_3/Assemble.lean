/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows074.rows074_3.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows074.rows074_3.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows074.rows074_3.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows074.rows074_3.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows074_3_layout : (m6_rows074_3_00 ++ (m6_rows074_3_08 ++ (m6_rows074_3_16 ++ (m6_rows074_3_24)))) = rows074_3 := rfl

theorem rows074_3_check : shardCheck rows074_3 = true := by
  change chainCheck rows074_3 (6321 : ℤ) (1280 : ℕ) (endVals (6321 : ℤ) (1280 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (6321 : ℤ) (1280 : ℕ) (endVals (6321 : ℤ) (1280 : ℕ)) = true) m6_rows074_3_layout) (M6Rows074.chainCheck_append m6_rows074_3_00 (m6_rows074_3_08 ++ (m6_rows074_3_16 ++ (m6_rows074_3_24))) (6321 : ℤ) (1280 : ℕ) (endVals (6321 : ℤ) (1280 : ℕ)) m6_rows074_3_00_check (M6Rows074.chainCheck_append m6_rows074_3_08 (m6_rows074_3_16 ++ (m6_rows074_3_24)) (25303 : ℤ) (5120 : ℕ) (endVals (25303 : ℤ) (5120 : ℕ)) m6_rows074_3_08_check (M6Rows074.chainCheck_append m6_rows074_3_16 (m6_rows074_3_24) (12661 : ℤ) (2560 : ℕ) (endVals (12661 : ℤ) (2560 : ℕ)) m6_rows074_3_16_check m6_rows074_3_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
