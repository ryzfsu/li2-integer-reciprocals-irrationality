/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows094.rows094_0.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows094.rows094_0.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows094.rows094_0.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows094.rows094_0.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows094_0_layout : (m6_rows094_0_00 ++ (m6_rows094_0_08 ++ (m6_rows094_0_16 ++ (m6_rows094_0_24)))) = rows094_0 := rfl

theorem rows094_0_check : shardCheck rows094_0 = true := by
  change chainCheck rows094_0 (973 : ℤ) (160 : ℕ) (endVals (973 : ℤ) (160 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (973 : ℤ) (160 : ℕ) (endVals (973 : ℤ) (160 : ℕ)) = true) m6_rows094_0_layout) (M6Rows094.chainCheck_append m6_rows094_0_00 (m6_rows094_0_08 ++ (m6_rows094_0_16 ++ (m6_rows094_0_24))) (973 : ℤ) (160 : ℕ) (endVals (973 : ℤ) (160 : ℕ)) m6_rows094_0_00_check (M6Rows094.chainCheck_append m6_rows094_0_08 (m6_rows094_0_16 ++ (m6_rows094_0_24)) (6231 : ℤ) (1024 : ℕ) (endVals (6231 : ℤ) (1024 : ℕ)) m6_rows094_0_08_check (M6Rows094.chainCheck_append m6_rows094_0_16 (m6_rows094_0_24) (15587 : ℤ) (2560 : ℕ) (endVals (15587 : ℤ) (2560 : ℕ)) m6_rows094_0_16_check m6_rows094_0_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
