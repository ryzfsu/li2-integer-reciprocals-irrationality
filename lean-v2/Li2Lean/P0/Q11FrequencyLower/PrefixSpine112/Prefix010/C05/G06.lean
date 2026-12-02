/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34959 20480 209773 122880 60840858321 10000000000 62962821145217486072067493457)
    (Row.mk 209773 122880 1639 960 60840858321 10000000000 491924989371099142675843602)
    (Row.mk 1639 960 69937 40960 60840858321 10000000000 20989992041872318766831395586)
    (Row.mk 69937 40960 20983 12288 30422210709 5000000000 6297355360356767606116325480)
    (Row.mk 20983 12288 209849 122880 30422210709 5000000000 62977131073354241100208409402)
    (Row.mk 209849 122880 17489 10240 30422210709 5000000000 5248392377914836887830957098) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
end
