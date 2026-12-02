/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15313 20480 91897 122880 5301784129 1250000000 40524514877575494304205098225)
    (Row.mk 91897 122880 22979 30720 5301784129 1250000000 10132048148247315615900440883)
    (Row.mk 22979 30720 6129 8192 5301784129 1250000000 2702124685185023266830123844)
    (Row.mk 6129 8192 45977 61440 8487413753 2000000000 20267773965971045115163143627)
    (Row.mk 45977 61440 91973 122880 8487413753 2000000000 40539225555497819362375769832)
    (Row.mk 91973 122880 3833 5120 8487413753 2000000000 1689287631185452771699884897) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
end
