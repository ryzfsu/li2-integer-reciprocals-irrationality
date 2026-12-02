/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6341 5120 152203 122880 7441463169 1250000000 52077687119889721499302202386)
    (Row.mk 152203 122880 76111 61440 7441463169 1250000000 26040648823563873344016613195)
    (Row.mk 76111 61440 50747 40960 7441463169 1250000000 17361636053311103082468812304)
    (Row.mk 50747 40960 7613 6144 5954119507 1000000000 2604425932915470516674081613)
    (Row.mk 7613 6144 152279 122880 5954119507 1000000000 52092129142259050258287242903)
    (Row.mk 152279 122880 25383 20480 5954119507 1000000000 8682623268630871415020186496) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
end
