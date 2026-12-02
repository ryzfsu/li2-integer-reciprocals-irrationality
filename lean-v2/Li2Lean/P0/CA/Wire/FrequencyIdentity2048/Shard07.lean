/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency07
public import Li2Lean.P0.CA.Frequency.FrozenData.Group07

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Wire.FrequencyIdentity2048

theorem shard07_eq : Receipt.Data.frequencyRows07 =
    CA.Frequency.Data.rows112 ++ (CA.Frequency.Data.rows113 ++ (CA.Frequency.Data.rows114 ++ (CA.Frequency.Data.rows115 ++ (CA.Frequency.Data.rows116 ++ (CA.Frequency.Data.rows117 ++ (CA.Frequency.Data.rows118 ++ (CA.Frequency.Data.rows119 ++ (CA.Frequency.Data.rows120 ++ (CA.Frequency.Data.rows121 ++ (CA.Frequency.Data.rows122 ++ (CA.Frequency.Data.rows123 ++ (CA.Frequency.Data.rows124 ++ (CA.Frequency.Data.rows125 ++ (CA.Frequency.Data.rows126 ++ (CA.Frequency.Data.rows127))))))))))))))) := by
  rfl

end Li2Lean.P0.CA.Wire.FrequencyIdentity2048
end
