/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7519 5120 36095 24576 61773025037 10000000000 11487134788537573132213129097)
    (Row.mk 36095 24576 90247 61440 61773025037 10000000000 28719632953182197135260430720)
    (Row.mk 90247 61440 60171 40960 61773025037 10000000000 19147619286427412659216382052)
    (Row.mk 60171 40960 45133 30720 30884459453 5000000000 14361612450360853726655369660)
    (Row.mk 45133 30720 180551 122880 30884459453 5000000000 57450041732849942670850249021)
    (Row.mk 180551 122880 6019 4096 30884459453 5000000000 1915121121783461279105089872) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
end
