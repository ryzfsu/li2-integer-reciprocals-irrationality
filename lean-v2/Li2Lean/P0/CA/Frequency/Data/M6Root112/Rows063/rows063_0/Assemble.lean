/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows063.rows063_0.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows063.rows063_0.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows063.rows063_0.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows063.rows063_0.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows063_0_layout : (m6_rows063_0_00 ++ (m6_rows063_0_08 ++ (m6_rows063_0_16 ++ (m6_rows063_0_24)))) = rows063_0 := rfl

theorem rows063_0_check : shardCheck rows063_0 = true := by
  change chainCheck rows063_0 (1357 : ℤ) (320 : ℕ) (endVals (1357 : ℤ) (320 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (1357 : ℤ) (320 : ℕ) (endVals (1357 : ℤ) (320 : ℕ)) = true) m6_rows063_0_layout) (M6Rows063.chainCheck_append m6_rows063_0_00 (m6_rows063_0_08 ++ (m6_rows063_0_16 ++ (m6_rows063_0_24))) (1357 : ℤ) (320 : ℕ) (endVals (1357 : ℤ) (320 : ℕ)) m6_rows063_0_00_check (M6Rows063.chainCheck_append m6_rows063_0_08 (m6_rows063_0_16 ++ (m6_rows063_0_24)) (21731 : ℤ) (5120 : ℕ) (endVals (21731 : ℤ) (5120 : ℕ)) m6_rows063_0_08_check (M6Rows063.chainCheck_append m6_rows063_0_16 (m6_rows063_0_24) (2175 : ℤ) (512 : ℕ) (endVals (2175 : ℤ) (512 : ℕ)) m6_rows063_0_16_check m6_rows063_0_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
