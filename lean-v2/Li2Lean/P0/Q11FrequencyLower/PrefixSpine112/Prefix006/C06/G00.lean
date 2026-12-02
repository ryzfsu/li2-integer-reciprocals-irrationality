/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3161 2560 151747 122880 59455260859 10000000000 51991030128620480032993968539)
    (Row.mk 151747 122880 75883 61440 59455260859 10000000000 25997320501570077458734361877)
    (Row.mk 75883 61440 10119 8192 59455260859 10000000000 3466550124210339028893267762)
    (Row.mk 10119 8192 37951 30720 5946486749 1000000000 13000465677167073271043427742)
    (Row.mk 37951 30720 151823 122880 5946486749 1000000000 52005473539682798521892137254)
    (Row.mk 151823 122880 25307 20480 5946486749 1000000000 8668180726033603591278004266) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
end
