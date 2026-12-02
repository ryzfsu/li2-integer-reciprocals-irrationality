/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16767 10240 201223 122880 12081524071 2000000000 61352098129434771728394956356)
    (Row.mk 201223 122880 100621 61440 12081524071 2000000000 30677839722565051191135741819)
    (Row.mk 100621 61440 67087 40960 12081524071 2000000000 20453086917332754138923042801)
    (Row.mk 67087 40960 629 384 1208194031 200000000 191758881406377491771535301)
    (Row.mk 629 384 201299 122880 1208194031 200000000 61366423339259252403048071410)
    (Row.mk 201299 122880 33553 20480 1208194031 200000000 10228334103275862055194136017) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
end
