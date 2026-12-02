/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3625 4096 108769 122880 48581633923 10000000000 43779160243995509894207307724)
    (Row.mk 108769 122880 27197 30720 48581633923 10000000000 10945703429852592602351797083)
    (Row.mk 27197 30720 36269 40960 48581633923 10000000000 14595489056844194866122340889)
    (Row.mk 36269 40960 54413 61440 12150148211 2500000000 21895060298684116368185347395)
    (Row.mk 54413 61440 21769 24576 12150148211 2500000000 8758754799984678605868022067)
    (Row.mk 21769 24576 567 640 12150148211 2500000000 228111600928146570910062455) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
end
