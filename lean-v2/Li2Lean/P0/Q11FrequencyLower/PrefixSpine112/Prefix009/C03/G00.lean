/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8089 5120 38831 24576 60275576481 10000000000 12003844521879257822601928729)
    (Row.mk 38831 24576 97087 61440 60275576481 10000000000 30011403659634573640549761280)
    (Row.mk 97087 61440 64731 40960 60275576481 10000000000 20008797339904542967636350428)
    (Row.mk 64731 40960 48553 30720 15068848653 2500000000 15007494177682855757461986853)
    (Row.mk 48553 30720 194231 122880 15068848653 2500000000 60033561392324218305461922830)
    (Row.mk 194231 122880 6475 4096 15068848653 2500000000 2001238202149790098851903278) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
end
