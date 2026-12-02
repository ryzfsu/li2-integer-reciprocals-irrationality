/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31121 20480 37349 24576 60627640721 10000000000 11724089931173279577761666552)
    (Row.mk 37349 24576 46691 30720 60627640721 10000000000 14656009543944171669547019695)
    (Row.mk 46691 30720 62261 40960 60627640721 10000000000 19542542228522495049685022129)
    (Row.mk 62261 40960 93401 61440 60620858689 10000000000 29315607592620325692256263508)
    (Row.mk 93401 61440 186821 122880 60620858689 10000000000 58634803674798043007560514597)
    (Row.mk 186821 122880 1557 1024 60620858689 10000000000 488653267952012643176999128) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
end
