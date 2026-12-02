/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6969 4096 209089 122880 60798685439 10000000000 62834025900073131410706482310)
    (Row.mk 209089 122880 52277 30720 60798685439 10000000000 15709400922323950097973941656)
    (Row.mk 52277 30720 69709 40960 60798685439 10000000000 20947060490100403394258873543)
    (Row.mk 69709 40960 104573 61440 7600269759 1250000000 31422379621545382110183791025)
    (Row.mk 104573 61440 41833 24576 7600269759 1250000000 12569667401533173123778087410)
    (Row.mk 41833 24576 2179 1280 7600269759 1250000000 654707445458624137186082587) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
end
