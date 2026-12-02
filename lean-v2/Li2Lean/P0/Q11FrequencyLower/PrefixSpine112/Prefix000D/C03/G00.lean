/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3073 5120 73771 122880 34364087293 10000000000 37000694034121104143245290409)
    (Row.mk 73771 122880 7379 12288 34364087293 10000000000 3700440527230700584725328871)
    (Row.mk 7379 12288 24603 40960 34364087293 10000000000 12336038823418637260688568208)
    (Row.mk 24603 40960 18457 30720 34392307053 10000000000 9252956906994981427526764840)
    (Row.mk 18457 30720 73847 122880 34392307053 10000000000 37015538745491146408571573505)
    (Row.mk 73847 122880 12311 20480 34392307053 10000000000 6169874970466944612008907277) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
end
