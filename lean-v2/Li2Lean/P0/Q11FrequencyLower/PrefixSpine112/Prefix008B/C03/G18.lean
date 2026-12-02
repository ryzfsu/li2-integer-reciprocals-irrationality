/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30589 20480 183553 122880 12275168369 2000000000 58017433143941861017449524214)
    (Row.mk 183553 122880 45893 30720 12275168369 2000000000 14505255847669753430847518812)
    (Row.mk 45893 30720 61197 40960 12275168369 2000000000 19341537875659289595002207259)
    (Row.mk 61197 40960 18361 12288 61362717451 10000000000 5802820385284036367163024692)
    (Row.mk 18361 12288 183629 122880 61362717451 10000000000 58031794068268435367502717909)
    (Row.mk 183629 122880 1913 1280 61362717451 10000000000 604535252846500212207604308) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
end
