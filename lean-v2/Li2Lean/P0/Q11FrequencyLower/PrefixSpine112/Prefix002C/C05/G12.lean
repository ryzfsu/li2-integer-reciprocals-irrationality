/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8369 10240 100447 122880 22840495053 5000000000 42176513411673002842700009258)
    (Row.mk 100447 122880 50233 61440 22840495053 5000000000 21090089071236316620118838767)
    (Row.mk 50233 61440 6699 8192 22840495053 5000000000 2812256189740272002284116430)
    (Row.mk 6699 8192 12563 15360 9140354061 2000000000 5273438440321802910415266518)
    (Row.mk 12563 15360 100523 122880 9140354061 2000000000 42191172171890740533640892988)
    (Row.mk 100523 122880 16757 20480 9140354061 2000000000 7032472799010017803374796175) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
end
