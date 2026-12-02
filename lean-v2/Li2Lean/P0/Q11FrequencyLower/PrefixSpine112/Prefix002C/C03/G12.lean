/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8293 10240 19907 24576 45346753837 10000000000 8400114848821375875942766032)
    (Row.mk 19907 24576 49777 61440 45346753837 10000000000 21002120143677499446149662520)
    (Row.mk 49777 61440 33191 40960 45346753837 10000000000 14002635434364038352997010553)
    (Row.mk 33191 40960 12449 15360 1814709621 400000000 5251446536415678734884320757)
    (Row.mk 12449 15360 99611 122880 1814709621 400000000 42015238252062142784206357357)
    (Row.mk 99611 122880 3321 4096 1814709621 400000000 1400630139510315021319361499) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
end
