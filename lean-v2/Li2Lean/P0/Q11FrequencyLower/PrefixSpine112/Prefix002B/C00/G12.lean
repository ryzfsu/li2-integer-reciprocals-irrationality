/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1575 2048 94519 122880 4344835167 1000000000 41031753609416204645448144972)
    (Row.mk 94519 122880 47269 61440 4344835167 1000000000 20517713587853928619074342206)
    (Row.mk 47269 61440 31519 40960 4344835167 1000000000 13679700237497867903511283708)
    (Row.mk 31519 40960 5911 7680 10867626817 2500000000 2565173388736335428003616559)
    (Row.mk 5911 7680 18919 24576 10867626817 2500000000 8209289539515813307265185978)
    (Row.mk 18919 24576 15769 20480 10867626817 2500000000 6841686857649103293741441826) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
end
