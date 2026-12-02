/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency01
public import Li2Lean.P0.CA.Frequency.FrozenData.Group01

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard01_eq : Receipt.Data.frequencyRows01 =
    CA.Frequency.Data.rows016 ++ (CA.Frequency.Data.rows017 ++ (CA.Frequency.Data.rows018 ++ (CA.Frequency.Data.rows019 ++ (CA.Frequency.Data.rows020 ++ (CA.Frequency.Data.rows021 ++ (CA.Frequency.Data.rows022 ++ (CA.Frequency.Data.rows023 ++ (CA.Frequency.Data.rows024 ++ (CA.Frequency.Data.rows025 ++ (CA.Frequency.Data.rows026 ++ (CA.Frequency.Data.rows027 ++ (CA.Frequency.Data.rows028 ++ (CA.Frequency.Data.rows029 ++ (CA.Frequency.Data.rows030 ++ (CA.Frequency.Data.rows031))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
