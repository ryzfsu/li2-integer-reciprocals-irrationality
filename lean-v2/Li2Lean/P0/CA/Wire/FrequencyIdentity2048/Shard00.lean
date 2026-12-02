/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency00
public import Li2Lean.P0.CA.Frequency.FrozenData.Group00

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard00_eq : Receipt.Data.frequencyRows00 =
    CA.Frequency.Data.rows000 ++ (CA.Frequency.Data.rows001 ++ (CA.Frequency.Data.rows002 ++ (CA.Frequency.Data.rows003 ++ (CA.Frequency.Data.rows004 ++ (CA.Frequency.Data.rows005 ++ (CA.Frequency.Data.rows006 ++ (CA.Frequency.Data.rows007 ++ (CA.Frequency.Data.rows008 ++ (CA.Frequency.Data.rows009 ++ (CA.Frequency.Data.rows010 ++ (CA.Frequency.Data.rows011 ++ (CA.Frequency.Data.rows012 ++ (CA.Frequency.Data.rows013 ++ (CA.Frequency.Data.rows014 ++ (CA.Frequency.Data.rows015))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
