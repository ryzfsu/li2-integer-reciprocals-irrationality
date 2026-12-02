/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7533 10240 18083 24576 8363319623 2000000000 8047511604262933017378287216)
    (Row.mk 18083 24576 45217 61440 8363319623 2000000000 20120619075814235067292523332)
    (Row.mk 45217 61440 30151 40960 8363319623 2000000000 13414972750218235198749084981)
    (Row.mk 30151 40960 11309 15360 41839764419 10000000000 5031074789800244216881344200)
    (Row.mk 11309 15360 90491 122880 41839764419 10000000000 40252278354878793602700288917)
    (Row.mk 90491 122880 3017 4096 41839764419 10000000000 1341865278669793368032240679) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
end
