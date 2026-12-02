/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7291 5120 175003 122880 61886614037 10000000000 56400732399417045057691070495)
    (Row.mk 175003 122880 87511 61440 61886614037 10000000000 28202163773842371552589187588)
    (Row.mk 87511 61440 58347 40960 61886614037 10000000000 18802640894863534730727568570)
    (Row.mk 58347 40960 8753 6144 15471904101 2500000000 2820575890506840030348431150)
    (Row.mk 8753 6144 175079 122880 15471904101 2500000000 56415112924325504077210275299)
    (Row.mk 175079 122880 29183 20480 15471904101 2500000000 9403118004526480961695730114) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
end
