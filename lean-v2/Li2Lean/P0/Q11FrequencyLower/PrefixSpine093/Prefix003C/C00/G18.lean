/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18809 20480 112873 122880 49915775919 10000000000 44567756750254835107439782045)
    (Row.mk 112873 122880 28223 30720 49915775919 10000000000 11142851279072958807570098447)
    (Row.mk 28223 30720 37637 40960 49915775919 10000000000 14858351153100974185751424200)
    (Row.mk 37637 40960 11293 12288 49933866853 10000000000 4457870177929375044465061387)
    (Row.mk 11293 12288 112949 122880 49933866853 10000000000 44582350076269970362562208670)
    (Row.mk 112949 122880 4707 5120 49933866853 10000000000 1857749931259884662320263516) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
end
