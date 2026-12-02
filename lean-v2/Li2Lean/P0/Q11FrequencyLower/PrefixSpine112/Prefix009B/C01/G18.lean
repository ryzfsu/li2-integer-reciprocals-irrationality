/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32869 20480 197233 122880 60298514083 10000000000 60599823816941277664043325547)
    (Row.mk 197233 122880 49313 30720 60298514083 10000000000 15150851755290944285039750216)
    (Row.mk 49313 30720 65757 40960 60298514083 10000000000 20202330072075430907393017107)
    (Row.mk 65757 40960 19729 12288 60299504129 10000000000 6061057340213044897858483494)
    (Row.mk 19729 12288 197309 122880 60299504129 10000000000 60614156578877870089562610818)
    (Row.mk 197309 122880 4111 2560 60299504129 10000000000 1262869578051462080148349075) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
end
