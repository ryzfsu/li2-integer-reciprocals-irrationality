/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13679 20480 82093 122880 38272362753 10000000000 38622526696932060637421786681)
    (Row.mk 82093 122880 1283 1920 38272362753 10000000000 603534709439190489343541991)
    (Row.mk 1283 1920 27377 40960 38272362753 10000000000 12876638691968614365496612708)
    (Row.mk 27377 40960 8215 12288 38297790829 10000000000 3863361071233516608827121248)
    (Row.mk 8215 12288 82169 122880 38297790829 10000000000 38637305313406306429164023408)
    (Row.mk 82169 122880 6849 10240 38297790829 10000000000 3220083323260783856457505718) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
end
