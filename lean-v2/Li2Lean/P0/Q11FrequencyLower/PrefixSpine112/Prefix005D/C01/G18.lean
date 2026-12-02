/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24357 20480 146161 122880 58445189147 10000000000 50928790817220434933176438357)
    (Row.mk 146161 122880 7309 6144 58445189147 10000000000 2546620304545198246541376636)
    (Row.mk 7309 6144 48733 40960 58445189147 10000000000 16978673783052056242233156364)
    (Row.mk 48733 40960 73109 61440 7307020513 1250000000 25469818295990165935054302649)
    (Row.mk 73109 61440 146237 122880 7307020513 1250000000 50943251819379738963702067432)
    (Row.mk 146237 122880 3047 2560 7307020513 1250000000 1061393063153284867995907887) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
end
