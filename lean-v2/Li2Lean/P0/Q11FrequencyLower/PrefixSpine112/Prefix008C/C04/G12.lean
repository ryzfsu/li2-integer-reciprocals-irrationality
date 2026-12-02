/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15627 10240 187543 122880 60542144597 10000000000 58771158800496779681230255404)
    (Row.mk 187543 122880 93781 61440 60542144597 10000000000 29387373448491509365450098943)
    (Row.mk 93781 61440 62527 40960 60542144597 10000000000 19592778327809137483488159047)
    (Row.mk 62527 40960 2345 1536 3783546573 625000000 734774038247897496525543558)
    (Row.mk 2345 1536 187619 122880 3783546573 625000000 58785511126198018973655235505)
    (Row.mk 187619 122880 31273 20480 3783546573 625000000 9798183197087984696559513974) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
end
