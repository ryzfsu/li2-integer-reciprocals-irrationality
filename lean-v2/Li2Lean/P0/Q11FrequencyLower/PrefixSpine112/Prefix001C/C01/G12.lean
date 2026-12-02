/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7001 10240 84031 122880 7825521613 2000000000 38999206320380718408989509941)
    (Row.mk 84031 122880 8405 12288 7825521613 2000000000 3900289747056034234839455367)
    (Row.mk 8405 12288 28023 40960 7825521613 2000000000 13002196195458879392120451488)
    (Row.mk 28023 40960 10511 15360 39152476131 10000000000 4876284958479920021229672030)
    (Row.mk 10511 15360 84107 122880 39152476131 10000000000 39013970714958258823624995469)
    (Row.mk 84107 122880 14021 20480 39152476131 10000000000 6502943621290513475376049699) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
end
