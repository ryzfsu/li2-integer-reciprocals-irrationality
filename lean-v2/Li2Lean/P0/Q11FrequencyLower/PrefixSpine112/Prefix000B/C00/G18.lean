/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2181 4096 65449 122880 599103301 200000000 35371124482731816297477773967)
    (Row.mk 65449 122880 16367 30720 599103301 200000000 8843713645755487294183763843)
    (Row.mk 16367 30720 21829 40960 599103301 200000000 11792861545751474913377029876)
    (Row.mk 21829 40960 32753 61440 29987876341 10000000000 17691157322721904690028432111)
    (Row.mk 32753 61440 13105 24576 29987876341 10000000000 7077208921520932633484002966)
    (Row.mk 13105 24576 2731 5120 29987876341 10000000000 1474573938489647493965232565) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
end
