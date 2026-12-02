/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1679 2560 80611 122880 18802623839 5000000000 38334229695491118941747581645)
    (Row.mk 80611 122880 8063 12288 18802623839 5000000000 3833792719379141914553849872)
    (Row.mk 8063 12288 26883 40960 18802623839 5000000000 12780541551969701529557823679)
    (Row.mk 26883 40960 20167 30720 1505244871 400000000 9586330520463660509475654980)
    (Row.mk 20167 30720 80687 122880 1505244871 400000000 38349019471638494120980802414)
    (Row.mk 80687 122880 13451 20480 1505244871 400000000 6392119470878519888126898550) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
end
