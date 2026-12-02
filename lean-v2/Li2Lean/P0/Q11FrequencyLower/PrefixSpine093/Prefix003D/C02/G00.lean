/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2439 2560 117091 122880 51222330659 10000000000 45377139149451577325875336330)
    (Row.mk 117091 122880 11711 12288 51222330659 10000000000 4538078253910240295984622387)
    (Row.mk 11711 12288 39043 40960 51222330659 10000000000 15128141968979163848610800475)
    (Row.mk 39043 40960 29287 30720 10247908331 2000000000 11347017313240524157206785055)
    (Row.mk 29287 30720 117167 122880 10247908331 2000000000 45391712577181470035685192347)
    (Row.mk 117167 122880 19531 20480 10247908331 2000000000 7565892646600143645972915546) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
end
