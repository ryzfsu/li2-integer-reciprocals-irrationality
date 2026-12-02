/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11827 10240 141943 122880 14399083021 2500000000 50125811915357130468776411692)
    (Row.mk 141943 122880 70981 61440 14399083021 2500000000 25064715348954313081653986226)
    (Row.mk 70981 61440 47327 40960 14399083021 2500000000 16711016488091771758030050536)
    (Row.mk 47327 40960 1775 1536 28804139417 5000000000 626708352680758779548740072)
    (Row.mk 1775 1536 142019 122880 28804139417 5000000000 50140286948468290968110693452)
    (Row.mk 142019 122880 23673 20480 28804139417 5000000000 8357317611050263932513583838) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
end
