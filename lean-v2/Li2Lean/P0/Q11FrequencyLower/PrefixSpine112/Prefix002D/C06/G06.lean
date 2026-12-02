/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17403 20480 104437 122880 23552443993 5000000000 42945521252058224780843635122)
    (Row.mk 104437 122880 13057 15360 23552443993 5000000000 5368647553647015357229164362)
    (Row.mk 13057 15360 6965 8192 23552443993 5000000000 2863522638703946513438163777)
    (Row.mk 6965 8192 52247 61440 47124782387 10000000000 21478249353107012899376589516)
    (Row.mk 52247 61440 104513 122880 47124782387 10000000000 42960157806147181349229371926)
    (Row.mk 104513 122880 8711 10240 47124782387 10000000000 3580318073363769688919156904) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
end
