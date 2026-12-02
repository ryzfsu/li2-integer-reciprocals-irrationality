/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 83 128 79699 122880 18594432271 5000000000 38156707020133315789141184400)
    (Row.mk 79699 122880 39859 61440 18594432271 5000000000 19080203133794846570495010177)
    (Row.mk 39859 61440 26579 40960 18594432271 5000000000 12721368492785380701592091503)
    (Row.mk 26579 40960 19939 30720 37215021819 10000000000 9541951163110832651747638671)
    (Row.mk 19939 30720 15955 24576 37215021819 10000000000 7634300757972384466616265879)
    (Row.mk 15955 24576 13299 20480 37215021819 10000000000 6362533815103762788268692388) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
end
