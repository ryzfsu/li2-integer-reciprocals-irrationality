/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4423 4096 132709 122880 108389397 19531250 48365098296517393254105444954)
    (Row.mk 132709 122880 16591 15360 108389397 19531250 6046090672542084272544001578)
    (Row.mk 16591 15360 44249 40960 108389397 19531250 16124117482046188046079971865)
    (Row.mk 44249 40960 66383 61440 55509328961 10000000000 24187989746963557887588125536)
    (Row.mk 66383 61440 26557 24576 55509328961 10000000000 9675921304741276100625336892)
    (Row.mk 26557 24576 11067 10240 55509328961 10000000000 4031936127956700708257800451) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
end
