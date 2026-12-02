/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13613 10240 32675 24576 61088795169 10000000000 10839656717005213610909270518)
    (Row.mk 32675 24576 81697 61440 61088795169 10000000000 27100943058434261901103816977)
    (Row.mk 81697 61440 54471 40960 61088795169 10000000000 18068496211969022986633179110)
    (Row.mk 54471 40960 20429 15360 61095030757 10000000000 6776136392768032027180014761)
    (Row.mk 20429 15360 163451 122880 61095030757 10000000000 54212693635582637577059135957)
    (Row.mk 163451 122880 5449 4096 61095030757 10000000000 1807209870540825478454417358) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
end
