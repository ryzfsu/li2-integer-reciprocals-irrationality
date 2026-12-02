/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency05
public import Li2Lean.P0.CA.Frequency.FrozenData.Group05

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard05_eq : Receipt.Data.frequencyRows05 =
    CA.Frequency.Data.rows080 ++ (CA.Frequency.Data.rows081 ++ (CA.Frequency.Data.rows082 ++ (CA.Frequency.Data.rows083 ++ (CA.Frequency.Data.rows084 ++ (CA.Frequency.Data.rows085 ++ (CA.Frequency.Data.rows086 ++ (CA.Frequency.Data.rows087 ++ (CA.Frequency.Data.rows088 ++ (CA.Frequency.Data.rows089 ++ (CA.Frequency.Data.rows090 ++ (CA.Frequency.Data.rows091 ++ (CA.Frequency.Data.rows092 ++ (CA.Frequency.Data.rows093 ++ (CA.Frequency.Data.rows094 ++ (CA.Frequency.Data.rows095))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
