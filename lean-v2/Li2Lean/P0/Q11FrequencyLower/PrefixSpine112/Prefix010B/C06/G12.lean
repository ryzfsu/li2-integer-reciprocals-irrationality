/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17831 10240 213991 122880 7640362571 1250000000 63756827005758569113696617735)
    (Row.mk 213991 122880 21401 12288 7640362571 1250000000 6376040272055990816373072779)
    (Row.mk 21401 12288 71343 40960 7640362571 1250000000 21254659475831877459690636165)
    (Row.mk 71343 40960 6689 3840 12225389359 2000000000 1992736066455220779095881038)
    (Row.mk 6689 3840 214067 122880 12225389359 2000000000 63771129817775528691392631373)
    (Row.mk 214067 122880 35681 20480 12225389359 2000000000 10629117583520391038688154991) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
end
