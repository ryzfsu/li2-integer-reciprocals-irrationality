/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3209 2048 192559 122880 60291766069 10000000000 59718073147001648129819588568)
    (Row.mk 192559 122880 96289 61440 60291766069 10000000000 29860829327465034634200088952)
    (Row.mk 96289 61440 64199 40960 60291766069 10000000000 19908414717762254877332647803)
    (Row.mk 64199 40960 24077 15360 60290793151 10000000000 7466103705259182247689050056)
    (Row.mk 24077 15360 38527 24576 60290793151 10000000000 11946483024258374531872384402)
    (Row.mk 38527 24576 32109 20480 60290793151 10000000000 9956000098490621931602015042) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
end
