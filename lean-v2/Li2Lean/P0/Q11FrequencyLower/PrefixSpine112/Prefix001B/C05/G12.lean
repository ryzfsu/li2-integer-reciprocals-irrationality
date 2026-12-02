/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6849 10240 82207 122880 9580800521 2500000000 38644694409514603816053850746)
    (Row.mk 82207 122880 41113 61440 9580800521 2500000000 19324194452286016627067736189)
    (Row.mk 41113 61440 5483 8192 9580800521 2500000000 2576805557620788321965487145)
    (Row.mk 5483 8192 10283 15360 2396787283 625000000 4831972223593013101287430983)
    (Row.mk 10283 15360 82283 122880 2396787283 625000000 38659472177878995497238931899)
    (Row.mk 82283 122880 13717 20480 2396787283 625000000 6443861088621102537564624316) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
end
