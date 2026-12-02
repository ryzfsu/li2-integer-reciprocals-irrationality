/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26067 20480 156421 122880 60193290779 10000000000 52878875441031661786183996460)
    (Row.mk 156421 122880 3911 3072 60193290779 10000000000 1322062070909876414054201253)
    (Row.mk 3911 3072 52153 40960 60193290779 10000000000 17628696739324022988741536827)
    (Row.mk 52153 40960 78239 61440 15050412767 2500000000 26444848792882759965034622121)
    (Row.mk 78239 61440 156497 122880 15050412767 2500000000 52893304939778229605080755578)
    (Row.mk 156497 122880 13043 10240 15050412767 2500000000 4408076023334418113547884478) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
end
