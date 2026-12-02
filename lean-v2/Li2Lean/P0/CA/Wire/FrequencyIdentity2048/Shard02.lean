/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency02
public import Li2Lean.P0.CA.Frequency.FrozenData.Group02

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard02_eq : Receipt.Data.frequencyRows02 =
    CA.Frequency.Data.rows032 ++ (CA.Frequency.Data.rows033 ++ (CA.Frequency.Data.rows034 ++ (CA.Frequency.Data.rows035 ++ (CA.Frequency.Data.rows036 ++ (CA.Frequency.Data.rows037 ++ (CA.Frequency.Data.rows038 ++ (CA.Frequency.Data.rows039 ++ (CA.Frequency.Data.rows040 ++ (CA.Frequency.Data.rows041 ++ (CA.Frequency.Data.rows042 ++ (CA.Frequency.Data.rows043 ++ (CA.Frequency.Data.rows044 ++ (CA.Frequency.Data.rows045 ++ (CA.Frequency.Data.rows046 ++ (CA.Frequency.Data.rows047))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
