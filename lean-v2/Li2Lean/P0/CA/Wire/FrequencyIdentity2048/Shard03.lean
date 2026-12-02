/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency03
public import Li2Lean.P0.CA.Frequency.FrozenData.Group03

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard03_eq : Receipt.Data.frequencyRows03 =
    CA.Frequency.Data.rows048 ++ (CA.Frequency.Data.rows049 ++ (CA.Frequency.Data.rows050 ++ (CA.Frequency.Data.rows051 ++ (CA.Frequency.Data.rows052 ++ (CA.Frequency.Data.rows053 ++ (CA.Frequency.Data.rows054 ++ (CA.Frequency.Data.rows055 ++ (CA.Frequency.Data.rows056 ++ (CA.Frequency.Data.rows057 ++ (CA.Frequency.Data.rows058 ++ (CA.Frequency.Data.rows059 ++ (CA.Frequency.Data.rows060 ++ (CA.Frequency.Data.rows061 ++ (CA.Frequency.Data.rows062 ++ (CA.Frequency.Data.rows063))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
