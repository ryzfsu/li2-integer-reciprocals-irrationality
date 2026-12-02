/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows004.rows004_0.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows004.rows004_0.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows004.rows004_0.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows004.rows004_0.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows004_0_layout : (m6_rows004_0_00 ++ (m6_rows004_0_08 ++ (m6_rows004_0_16 ++ (m6_rows004_0_24)))) = rows004_0 := rfl

theorem rows004_0_check : shardCheck rows004_0 = true := by
  change chainCheck rows004_0 (59 : ℤ) (80 : ℕ) (endVals (59 : ℤ) (80 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (59 : ℤ) (80 : ℕ) (endVals (59 : ℤ) (80 : ℕ)) = true) m6_rows004_0_layout) (M6Rows004.chainCheck_append m6_rows004_0_00 (m6_rows004_0_08 ++ (m6_rows004_0_16 ++ (m6_rows004_0_24))) (59 : ℤ) (80 : ℕ) (endVals (59 : ℤ) (80 : ℕ)) m6_rows004_0_00_check (M6Rows004.chainCheck_append m6_rows004_0_08 (m6_rows004_0_16 ++ (m6_rows004_0_24)) (759 : ℤ) (1024 : ℕ) (endVals (759 : ℤ) (1024 : ℕ)) m6_rows004_0_08_check (M6Rows004.chainCheck_append m6_rows004_0_16 (m6_rows004_0_24) (1907 : ℤ) (2560 : ℕ) (endVals (1907 : ℤ) (2560 : ℕ)) m6_rows004_0_16_check m6_rows004_0_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
