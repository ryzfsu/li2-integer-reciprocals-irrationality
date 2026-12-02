/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8279 5120 39743 24576 30165001833 5000000000 12175857272380772877197148557)
    (Row.mk 39743 24576 99367 61440 30165001833 5000000000 30441434428248412817106968027)
    (Row.mk 99367 61440 66251 40960 30165001833 5000000000 20295483780685120712097552533)
    (Row.mk 66251 40960 49693 30720 60331443143 10000000000 15222508454645267130612629778)
    (Row.mk 49693 30720 198791 122880 60331443143 10000000000 60893616286075539043636534121)
    (Row.mk 198791 122880 6627 4096 60331443143 10000000000 2029906624818012252387801477) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
end
