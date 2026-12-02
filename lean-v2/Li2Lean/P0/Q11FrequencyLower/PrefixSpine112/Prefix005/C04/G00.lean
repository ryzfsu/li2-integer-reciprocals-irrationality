/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1419 1280 136243 122880 704222337 125000000 49039430115392477289501041424)
    (Row.mk 136243 122880 68131 61440 704222337 125000000 24521526958210922068953428478)
    (Row.mk 68131 61440 45427 40960 704222337 125000000 16348892566722283524335320071)
    (Row.mk 45427 40960 6815 6144 14087747351 2500000000 2452515073331566372245577345)
    (Row.mk 6815 6144 136319 122880 14087747351 2500000000 49053925215819104453484168249)
    (Row.mk 136319 122880 22723 20480 14087747351 2500000000 8176258157955668358128342001) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
end
