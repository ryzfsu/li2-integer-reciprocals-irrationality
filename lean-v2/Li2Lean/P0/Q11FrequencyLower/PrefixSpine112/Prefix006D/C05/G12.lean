/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13537 10240 162463 122880 1219728689 200000000 54025346948984178009036788834)
    (Row.mk 162463 122880 81241 61440 1219728689 200000000 27014475049214920439155862440)
    (Row.mk 81241 61440 54167 40960 1219728689 200000000 18010851078316083607531948754)
    (Row.mk 54167 40960 4063 3072 60992973483 10000000000 1350903908963549845339807617)
    (Row.mk 4063 3072 162539 122880 60992973483 10000000000 54039759469213655124046467964)
    (Row.mk 162539 122880 27093 20480 60992973483 10000000000 9007227094494303221330850488) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
end
