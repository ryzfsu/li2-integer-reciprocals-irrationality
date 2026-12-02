/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19379 20480 116293 122880 50980133307 10000000000 45224097014671418838618395548)
    (Row.mk 116293 122880 14539 15360 50980133307 10000000000 5653467665668751703735803447)
    (Row.mk 14539 15360 38777 40960 50980133307 10000000000 15077128537996887161508608717)
    (Row.mk 38777 40960 11635 12288 25498755057 5000000000 4523502988059868875955877199)
    (Row.mk 11635 12288 116369 122880 25498755057 5000000000 45238674125179420063521100314)
    (Row.mk 116369 122880 9699 10240 25498755057 5000000000 3770193195644848188099369206) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
end
