/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14981 10240 179791 122880 30908083543 5000000000 57306356067981677030557674765)
    (Row.mk 179791 122880 17981 12288 30908083543 5000000000 5730994842031925506589511752)
    (Row.mk 17981 12288 59943 40960 30908083543 5000000000 19104513587275051393177646229)
    (Row.mk 59943 40960 22481 15360 618129823 100000000 7164641636562676374042298206)
    (Row.mk 22481 15360 179867 122880 618129823 100000000 57320725412350061608493862239)
    (Row.mk 179867 122880 29981 20480 618129823 100000000 9554052953562190269277111641) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
end
