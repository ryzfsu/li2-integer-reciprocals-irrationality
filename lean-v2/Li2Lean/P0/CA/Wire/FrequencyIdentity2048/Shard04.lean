/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency04
public import Li2Lean.P0.CA.Frequency.FrozenData.Group04

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard04_eq : Receipt.Data.frequencyRows04 =
    CA.Frequency.Data.rows064 ++ (CA.Frequency.Data.rows065 ++ (CA.Frequency.Data.rows066 ++ (CA.Frequency.Data.rows067 ++ (CA.Frequency.Data.rows068 ++ (CA.Frequency.Data.rows069 ++ (CA.Frequency.Data.rows070 ++ (CA.Frequency.Data.rows071 ++ (CA.Frequency.Data.rows072 ++ (CA.Frequency.Data.rows073 ++ (CA.Frequency.Data.rows074 ++ (CA.Frequency.Data.rows075 ++ (CA.Frequency.Data.rows076 ++ (CA.Frequency.Data.rows077 ++ (CA.Frequency.Data.rows078 ++ (CA.Frequency.Data.rows079))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
