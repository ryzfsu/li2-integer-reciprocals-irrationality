/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows080.rows080_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows080.rows080_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows080.rows080_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows080.rows080_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows080_1_layout : (m6_rows080_1_00 ++ (m6_rows080_1_08 ++ (m6_rows080_1_16 ++ (m6_rows080_1_24)))) = rows080_1 := rfl

theorem rows080_1_check : shardCheck rows080_1 = true := by
  change chainCheck rows080_1 (6739 : ℤ) (1280 : ℕ) (endVals (6739 : ℤ) (1280 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (6739 : ℤ) (1280 : ℕ) (endVals (6739 : ℤ) (1280 : ℕ)) = true) m6_rows080_1_layout) (M6Rows080.chainCheck_append m6_rows080_1_00 (m6_rows080_1_08 ++ (m6_rows080_1_16 ++ (m6_rows080_1_24))) (6739 : ℤ) (1280 : ℕ) (endVals (6739 : ℤ) (1280 : ℕ)) m6_rows080_1_00_check (M6Rows080.chainCheck_append m6_rows080_1_08 (m6_rows080_1_16 ++ (m6_rows080_1_24)) (5395 : ℤ) (1024 : ℕ) (endVals (5395 : ℤ) (1024 : ℕ)) m6_rows080_1_08_check (M6Rows080.chainCheck_append m6_rows080_1_16 (m6_rows080_1_24) (13497 : ℤ) (2560 : ℕ) (endVals (13497 : ℤ) (2560 : ℕ)) m6_rows080_1_16_check m6_rows080_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
