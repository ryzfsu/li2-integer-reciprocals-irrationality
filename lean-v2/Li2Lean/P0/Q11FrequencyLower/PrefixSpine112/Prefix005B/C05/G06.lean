/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23407 20480 140461 122880 57281225891 10000000000 49843496721296687006136702404)
    (Row.mk 140461 122880 439 384 57281225891 10000000000 155772239928580330420357688)
    (Row.mk 439 384 46833 40960 57281225891 10000000000 16616912272177788294508439782)
    (Row.mk 46833 40960 70259 61440 57293504589 10000000000 24927178419731625172291781051)
    (Row.mk 70259 61440 140537 122880 57293504589 10000000000 49857976845938946951364410602)
    (Row.mk 140537 122880 11713 10240 57293504589 10000000000 4155133069663669873349985410) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
end
