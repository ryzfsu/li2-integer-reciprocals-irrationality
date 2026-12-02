/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17451 10240 209431 122880 30409817981 5000000000 62898424849984734606270755092)
    (Row.mk 209431 122880 20945 12288 30409817981 5000000000 6290200249151120091006010097)
    (Row.mk 20945 12288 69823 40960 30409817981 5000000000 20968526708281873526112276531)
    (Row.mk 69823 40960 13093 7680 3801447143 625000000 3931822359374336953255528060)
    (Row.mk 13093 7680 209507 122880 3801447143 625000000 62912735366943910251187431672)
    (Row.mk 209507 122880 34921 20480 3801447143 625000000 10486052162618429095747388669) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
end
