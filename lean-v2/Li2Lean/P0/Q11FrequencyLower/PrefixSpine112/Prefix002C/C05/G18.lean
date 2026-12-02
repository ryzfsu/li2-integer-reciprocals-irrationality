/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16757 20480 100561 122880 4572253767 1000000000 42198501389089594668121141218)
    (Row.mk 100561 122880 5029 6144 4572253767 1000000000 2110108297849313704665662118)
    (Row.mk 5029 6144 33533 40960 4572253767 1000000000 14068610165919070868031633719)
    (Row.mk 33533 40960 50309 61440 45743292177 10000000000 21104747505704737601042269274)
    (Row.mk 50309 61440 100637 122880 45743292177 10000000000 42213159497950124383382585885)
    (Row.mk 100637 122880 2097 2560 45743292177 10000000000 879517165778879586243838928) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C05
end
