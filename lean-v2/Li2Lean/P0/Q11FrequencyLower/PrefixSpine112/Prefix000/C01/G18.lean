/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10373 20480 62257 122880 28014411591 10000000000 34743801860053958375102117206)
    (Row.mk 62257 122880 15569 30720 28014411591 10000000000 8686884977506069451961472646)
    (Row.mk 15569 30720 4153 8192 28014411591 10000000000 2316751860759808582812431700)
    (Row.mk 4153 8192 31157 61440 28052078519 10000000000 17377507932094095784186893462)
    (Row.mk 31157 61440 62333 122880 28052078519 10000000000 34758753768413139727837600183)
    (Row.mk 62333 122880 1299 2560 28052078519 10000000000 724218575501825827440469430) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
end
