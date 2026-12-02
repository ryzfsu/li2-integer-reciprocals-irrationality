/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6911 5120 165883 122880 30672202453 5000000000 54673708033773946105429468814)
    (Row.mk 165883 122880 82951 61440 30672202453 5000000000 27338654448657975791654676642)
    (Row.mk 82951 61440 55307 40960 30672202453 5000000000 18226969916128381108311450768)
    (Row.mk 55307 40960 8297 6144 61349754123 10000000000 2734225529349199262492098455)
    (Row.mk 8297 6144 165959 122880 61349754123 10000000000 54688111413114940620108776117)
    (Row.mk 165959 122880 27663 20480 61349754123 10000000000 9115285371130078673428743884) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
end
