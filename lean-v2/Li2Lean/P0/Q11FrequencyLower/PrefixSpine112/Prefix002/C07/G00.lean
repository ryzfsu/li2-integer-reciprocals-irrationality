/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3909 5120 18767 24576 21590708531 5000000000 8179897100981441378994300518)
    (Row.mk 18767 24576 46927 61440 21590708531 5000000000 20451580069356314985709719737)
    (Row.mk 46927 61440 31291 40960 21590708531 5000000000 13635611580908327953971159646)
    (Row.mk 31291 40960 23473 30720 21601868537 5000000000 10227627329238074163771016636)
    (Row.mk 23473 30720 93911 122880 21601868537 5000000000 40914183861402593490433906957)
    (Row.mk 93911 122880 3131 4096 21601868537 5000000000 1363928612536129885324019516) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
end
