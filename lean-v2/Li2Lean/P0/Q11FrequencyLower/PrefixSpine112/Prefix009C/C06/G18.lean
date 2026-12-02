/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33857 20480 203161 122880 30242710271 5000000000 61717347125430624639076562374)
    (Row.mk 203161 122880 10159 6144 30242710271 5000000000 3086046377432673025894240625)
    (Row.mk 10159 6144 67733 40960 30242710271 5000000000 20574835987734970269777884829)
    (Row.mk 67733 40960 101609 61440 60487918063 10000000000 30864044184543242206329826037)
    (Row.mk 101609 61440 203237 122880 60487918063 10000000000 61731668766299689873384433196)
    (Row.mk 203237 122880 8469 5120 60487918063 10000000000 2572302048118584807642474116) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
end
