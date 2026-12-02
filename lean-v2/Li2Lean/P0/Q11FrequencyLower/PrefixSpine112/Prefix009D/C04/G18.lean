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

theorem g18 : chainSix packedCoefficients
    (Row.mk 34313 20480 205897 122880 30308686059 5000000000 62232839518259489618145601930)
    (Row.mk 205897 122880 51479 30720 30308686059 5000000000 15559104677041956789951144790)
    (Row.mk 51479 30720 13729 8192 30308686059 5000000000 4149333192641231275820985660)
    (Row.mk 13729 8192 102977 61440 15155091829 2500000000 31121788531306437287406027717)
    (Row.mk 102977 61440 205973 122880 15155091829 2500000000 62247156227152502157413564808)
    (Row.mk 205973 122880 8583 5120 15155091829 2500000000 2593780640968283759638219478) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
end
