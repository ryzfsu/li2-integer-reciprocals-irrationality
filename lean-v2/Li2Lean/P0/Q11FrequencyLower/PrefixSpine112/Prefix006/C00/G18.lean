/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24889 20480 149353 122880 59038806271 10000000000 51535942845753012498590752115)
    (Row.mk 149353 122880 37343 30720 59038806271 10000000000 12884888893084880142428789413)
    (Row.mk 37343 30720 49797 40960 59038806271 10000000000 17181056094677886149929382281)
    (Row.mk 49797 40960 14941 12288 59049012801 10000000000 5154678098083855738225027380)
    (Row.mk 14941 12288 149429 122880 59049012801 10000000000 51550393662757347719877812660)
    (Row.mk 149429 122880 6227 5120 59049012801 10000000000 2148083597074714955212661171) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
end
