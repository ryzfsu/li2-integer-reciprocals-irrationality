/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6475 4096 194269 122880 60275238203 10000000000 60040730727241564838324372447)
    (Row.mk 194269 122880 12143 7680 60275238203 10000000000 3752769711285593209028983987)
    (Row.mk 12143 7680 64769 40960 60275238203 10000000000 20015966674826389832436196037)
    (Row.mk 64769 40960 97163 61440 12055021417 2000000000 30025742329486142951474944421)
    (Row.mk 97163 61440 38869 24576 12055021417 2000000000 12011013856810105352072084407)
    (Row.mk 38869 24576 16197 10240 12055021417 2000000000 5004887824976298155126574606) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
end
