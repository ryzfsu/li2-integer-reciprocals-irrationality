/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6855 4096 205669 122880 7575685773 1250000000 62189888579127637133912637936)
    (Row.mk 205669 122880 25711 15360 7575685773 1250000000 7774183483830281108329841056)
    (Row.mk 25711 15360 68569 40960 7575685773 1250000000 20732349051227210088628326780)
    (Row.mk 68569 40960 102863 61440 60608443369 10000000000 31100313214123622215890288255)
    (Row.mk 102863 61440 41149 24576 60608443369 10000000000 12440841138868110824847993126)
    (Row.mk 41149 24576 17147 10240 60608443369 10000000000 5183982079330251813588560821) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
end
