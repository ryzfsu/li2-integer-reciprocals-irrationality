/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 579 512 138979 122880 14239386363 2500000000 49561081351236852840193649176)
    (Row.mk 138979 122880 69499 61440 14239386363 2500000000 24782351351103808753305284301)
    (Row.mk 69499 61440 46339 40960 14239386363 2500000000 16522774678811343782683931522)
    (Row.mk 46339 40960 34759 30720 56970151981 10000000000 12392986338479940998500204285)
    (Row.mk 34759 30720 27811 24576 56970151981 10000000000 9915113330933696796953306182)
    (Row.mk 27811 24576 23179 20480 56970151981 10000000000 8263197989780643128648898847) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
end
