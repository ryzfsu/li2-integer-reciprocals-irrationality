/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25611 20480 30737 24576 59773629593 10000000000 10471853026177745576408941247)
    (Row.mk 30737 24576 19213 15360 59773629593 10000000000 6545359317667919426915408268)
    (Row.mk 19213 15360 51241 40960 59773629593 10000000000 17455494645865699521321236559)
    (Row.mk 51241 40960 76871 61440 59782732847 10000000000 26185046659826446771512965821)
    (Row.mk 76871 61440 153761 122880 59782732847 10000000000 52373702687513675746613618455)
    (Row.mk 153761 122880 2563 2048 59782732847 10000000000 872955200686372995802751159) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
end
