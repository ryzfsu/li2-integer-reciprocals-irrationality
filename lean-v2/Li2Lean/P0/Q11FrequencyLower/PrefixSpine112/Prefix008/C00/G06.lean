/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5943 4096 178309 122880 30938135833 5000000000 57026119045054886040584717302)
    (Row.mk 178309 122880 22291 15360 30938135833 5000000000 7128714031072622151064927381)
    (Row.mk 22291 15360 59449 40960 30938135833 5000000000 19011101813704975798563369883)
    (Row.mk 59449 40960 89183 61440 61874700009 10000000000 28518449311329407020189634430)
    (Row.mk 89183 61440 35677 24576 61874700009 10000000000 11408098358642942810211108188)
    (Row.mk 35677 24576 14867 10240 61874700009 10000000000 4753673746065391983878716606) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
end
