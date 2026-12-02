/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4023 5120 96571 122880 22118711317 5000000000 41428329885882252069511116706)
    (Row.mk 96571 122880 9659 12288 22118711317 5000000000 4143200031072904964820648972)
    (Row.mk 9659 12288 32203 40960 22118711317 5000000000 13811890235636373010635783352)
    (Row.mk 32203 40960 24157 30720 8851818533 2000000000 10359835268607519373253096067)
    (Row.mk 24157 30720 96647 122880 8851818533 2000000000 41443011413299539545982968691)
    (Row.mk 96647 122880 16111 20480 8851818533 2000000000 6907780287254186158102829834) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
end
