/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30779 20480 184693 122880 952985371 156250000 58232829538448682453977896504)
    (Row.mk 184693 122880 23089 15360 952985371 156250000 7279552395287596500622716854)
    (Row.mk 23089 15360 61577 40960 952985371 156250000 19413336258609986229519076100)
    (Row.mk 61577 40960 18475 12288 60975414147 10000000000 5824359837903815113841647619)
    (Row.mk 18475 12288 184769 122880 60975414147 10000000000 58247187971927257512290506140)
    (Row.mk 184769 122880 15399 10240 60975414147 10000000000 4854231462874932124339942688) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
end
