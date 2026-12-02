/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33211 20480 39857 24576 30172557351 5000000000 12197351455236351607837058595)
    (Row.mk 39857 24576 24913 15360 30172557351 5000000000 7623792437554263036682348158)
    (Row.mk 24913 15360 66441 40960 30172557351 5000000000 20331307238566566727740964896)
    (Row.mk 66441 40960 99671 61440 30173355971 5000000000 30498751960990064504854178959)
    (Row.mk 99671 61440 199361 122880 30173355971 5000000000 61001086119276973698266135619)
    (Row.mk 199361 122880 3323 2048 30173355971 5000000000 1016744471793196946641335039) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
end
