/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12321 10240 147871 122880 58768549453 10000000000 51254104029859214385047937443)
    (Row.mk 147871 122880 14789 12288 58768549453 10000000000 5125771792777167348865082765)
    (Row.mk 14789 12288 49303 40960 58768549453 10000000000 17087110603514918219185278315)
    (Row.mk 49303 40960 18491 15360 29389558399 5000000000 6408118209772707451005781905)
    (Row.mk 18491 15360 147947 122880 29389558399 5000000000 51268559530685589140254739875)
    (Row.mk 147947 122880 24661 20480 29389558399 5000000000 8545362228009957189749268927) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
end
