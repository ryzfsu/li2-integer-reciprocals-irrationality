/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14031 10240 168391 122880 61559074641 10000000000 55148915096627333101411813673)
    (Row.mk 168391 122880 16841 12288 61559074641 10000000000 5515251433481730448107666661)
    (Row.mk 16841 12288 56143 40960 61559074641 10000000000 18385371186951365733988945610)
    (Row.mk 56143 40960 329 240 30781721333 5000000000 107733814013164238837914394)
    (Row.mk 329 240 168467 122880 30781721333 5000000000 55163311976477662122220804804)
    (Row.mk 168467 122880 28081 20480 30781721333 5000000000 9194485194344865079481595789) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C02
end
