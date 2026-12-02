/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12967 10240 155623 122880 60074584757 10000000000 52727352349188737370730080058)
    (Row.mk 155623 122880 77821 61440 60074584757 10000000000 26365480163068934393251981754)
    (Row.mk 77821 61440 51887 40960 60074584757 10000000000 17578189429727143471831668598)
    (Row.mk 51887 40960 973 768 3755197879 625000000 329613601489514226325117414)
    (Row.mk 973 768 155699 122880 3755197879 625000000 52741784173563259338464243400)
    (Row.mk 155699 122880 25953 20480 3755197879 625000000 8790898682484538694262007649) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
end
