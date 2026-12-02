/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 7235 4096 217069 122880 61349178447 10000000000 64335991140173630344569163223)
    (Row.mk 217069 122880 53 30 61349178447 10000000000 15707901757274110323412574)
    (Row.mk 53 30 72369 40960 61349178447 10000000000 21447713349253590347830697892)
    (Row.mk 72369 40960 108563 61440 6135350987 1000000000 32173357245036475770759623979)
    (Row.mk 108563 61440 43429 24576 6135350987 1000000000 12870057784946514562633514873)
    (Row.mk 43429 24576 18097 10240 6135350987 1000000000 5362821945978409167227246821) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
end
