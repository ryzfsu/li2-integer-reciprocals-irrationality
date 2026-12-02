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

theorem g06 : chainSix packedCoefficients
    (Row.mk 16719 20480 100333 122880 45639391111 10000000000 42154524455946564664882475664)
    (Row.mk 100333 122880 49 60 45639391111 10000000000 20585053393507870481823004)
    (Row.mk 49 60 33457 40960 45639391111 10000000000 14053951405550318683746838515)
    (Row.mk 33457 40960 10039 12288 45660197043 10000000000 4216551905619417173470327741)
    (Row.mk 10039 12288 100409 122880 45660197043 10000000000 42169183868540858434421235414)
    (Row.mk 100409 122880 8369 10240 45660197043 10000000000 3514404054474842189136149301) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
end
