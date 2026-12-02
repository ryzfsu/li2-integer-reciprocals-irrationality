/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8711 10240 104551 122880 47144664311 10000000000 42967475928874760181371155012)
    (Row.mk 104551 122880 10457 12288 47144664311 10000000000 4297113495168232043766931741)
    (Row.mk 10457 12288 34863 40960 47144664311 10000000000 14324931316264827366183909155)
    (Row.mk 34863 40960 3269 3840 2358226689 500000000 1343076653756806498277123945)
    (Row.mk 3269 3840 104627 122880 2358226689 500000000 42982111865958858476700287083)
    (Row.mk 104627 122880 17441 20480 2358226689 500000000 7164295131004031985728919557) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
end
