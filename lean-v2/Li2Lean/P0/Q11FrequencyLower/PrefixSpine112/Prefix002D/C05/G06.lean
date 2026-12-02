/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17327 20480 103981 122880 46945283331 10000000000 42857693263642601710391955100)
    (Row.mk 103981 122880 325 384 46945283331 10000000000 133941728313672396899680049)
    (Row.mk 325 384 34673 40960 46945283331 10000000000 14288337610404794898710597299)
    (Row.mk 34673 40960 52019 61440 939305553 200000000 21434336288083443225645859400)
    (Row.mk 52019 61440 104057 122880 939305553 200000000 42872332295239301638254527908)
    (Row.mk 104057 122880 8673 10240 939305553 200000000 3572999332369854775966974841) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
end
