/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31843 20480 191077 122880 6032887809 1000000000 59438373895773727056141554361)
    (Row.mk 191077 122880 23887 15360 6032887809 1000000000 7430245019455282904884061953)
    (Row.mk 23887 15360 12741 8192 6032887809 1000000000 3963036427053554688741684134)
    (Row.mk 12741 8192 95567 61440 60326997803 10000000000 29724566323129327567067740106)
    (Row.mk 95567 61440 191153 122880 60326997803 10000000000 59452718877010024021297446778)
    (Row.mk 191153 122880 15931 10240 60326997803 10000000000 4954692091504931911441355607) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
end
