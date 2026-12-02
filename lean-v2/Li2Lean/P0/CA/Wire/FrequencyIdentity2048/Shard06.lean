/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency06
public import Li2Lean.P0.CA.Frequency.FrozenData.Group06

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard06_eq : Receipt.Data.frequencyRows06 =
    CA.Frequency.Data.rows096 ++ (CA.Frequency.Data.rows097 ++ (CA.Frequency.Data.rows098 ++ (CA.Frequency.Data.rows099 ++ (CA.Frequency.Data.rows100 ++ (CA.Frequency.Data.rows101 ++ (CA.Frequency.Data.rows102 ++ (CA.Frequency.Data.rows103 ++ (CA.Frequency.Data.rows104 ++ (CA.Frequency.Data.rows105 ++ (CA.Frequency.Data.rows106 ++ (CA.Frequency.Data.rows107 ++ (CA.Frequency.Data.rows108 ++ (CA.Frequency.Data.rows109 ++ (CA.Frequency.Data.rows110 ++ (CA.Frequency.Data.rows111))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
