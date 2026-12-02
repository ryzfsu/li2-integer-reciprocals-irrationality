/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27093 20480 162577 122880 60999493803 10000000000 54046965651801070300955459393)
    (Row.mk 162577 122880 40649 30720 60999493803 10000000000 13512642180930497805066063587)
    (Row.mk 40649 30720 10841 8192 60999493803 10000000000 3603611452182077637681103805)
    (Row.mk 10841 8192 81317 61440 15251498847 2500000000 27028887414415586058677287444)
    (Row.mk 81317 61440 162653 122880 15251498847 2500000000 54061377862024594960696339662)
    (Row.mk 162653 122880 3389 2560 15251498847 2500000000 1126353768381541947541131150) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
end
