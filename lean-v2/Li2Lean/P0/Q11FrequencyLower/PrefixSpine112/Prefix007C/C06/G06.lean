/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5791 4096 173749 122880 61855598319 10000000000 56163427383374199584438590284)
    (Row.mk 173749 122880 21721 15360 61855598319 10000000000 7020877910794289999582079175)
    (Row.mk 21721 15360 57929 40960 61855598319 10000000000 18723539725942661241365880634)
    (Row.mk 57929 40960 86903 61440 3866085429 625000000 28087107528898700231115012098)
    (Row.mk 86903 61440 34765 24576 3866085429 625000000 11235562185252955866738590100)
    (Row.mk 34765 24576 14487 10240 3866085429 625000000 4681783898602694074040349595) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
end
