/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6285 4096 188569 122880 60456846453 10000000000 58964901686341489561799497937)
    (Row.mk 188569 122880 47147 30720 60456846453 10000000000 14742122310797075548350813904)
    (Row.mk 47147 30720 62869 40960 60456846453 10000000000 19657358930030640935709957542)
    (Row.mk 62869 40960 94313 61440 604527787 100000000 29487832163527082982521847877)
    (Row.mk 94313 61440 37729 24576 604527787 100000000 11795850370815369156536636297)
    (Row.mk 37729 24576 7861 5120 604527787 100000000 2457618307131740663716656228) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
end
