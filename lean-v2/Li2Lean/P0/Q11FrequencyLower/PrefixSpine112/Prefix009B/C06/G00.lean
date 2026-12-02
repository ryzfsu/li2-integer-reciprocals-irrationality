/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4149 2560 199171 122880 12068393321 2000000000 60965263741857210600657483248)
    (Row.mk 199171 122880 19919 12288 12068393321 2000000000 6096884602006332943130945282)
    (Row.mk 19919 12288 66403 40960 12068393321 2000000000 20324142763091063396758841844)
    (Row.mk 66403 40960 49807 30720 30171766449 5000000000 15244002637372094609109219267)
    (Row.mk 49807 30720 199247 122880 30171766449 5000000000 60979592800710479352111906913)
    (Row.mk 199247 122880 33211 20480 30171766449 5000000000 10163862507156846290529862380) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
end
