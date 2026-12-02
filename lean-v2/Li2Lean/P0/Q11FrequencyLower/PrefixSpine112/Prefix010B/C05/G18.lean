/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 7121 4096 213649 122880 61098745027 10000000000 63692462792804118330774556363)
    (Row.mk 213649 122880 53417 30720 61098745027 10000000000 15924009662353282212155769671)
    (Row.mk 53417 30720 71229 40960 61098745027 10000000000 21233204832710885368427589767)
    (Row.mk 71229 40960 106853 61440 15275689089 2500000000 31851595169482014340464966842)
    (Row.mk 106853 61440 42745 24576 15275689089 2500000000 12741353234381714970903852806)
    (Row.mk 42745 24576 4453 2560 15275689089 2500000000 1327298791603492137580625340) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
end
