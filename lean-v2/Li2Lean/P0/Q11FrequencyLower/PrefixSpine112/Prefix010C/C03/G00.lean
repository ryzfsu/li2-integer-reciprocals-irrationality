/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 9001 5120 216043 122880 61272056177 10000000000 64142959025317544696157668804)
    (Row.mk 216043 122880 108031 61440 61272056177 10000000000 32073266949108520441350411184)
    (Row.mk 108031 61440 72027 40960 61272056177 10000000000 21383369587797370181607025312)
    (Row.mk 72027 40960 10805 6144 30638149011 5000000000 3207684181042202248890922527)
    (Row.mk 10805 6144 216119 122880 30638149011 5000000000 64157258470574135186398460090)
    (Row.mk 216119 122880 36023 20480 30638149011 5000000000 10693472218763945314125770111) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
end
