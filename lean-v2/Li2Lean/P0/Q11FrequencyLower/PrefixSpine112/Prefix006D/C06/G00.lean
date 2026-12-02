/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3389 2560 162691 122880 61012478207 10000000000 54068583889702007370873785689)
    (Row.mk 162691 122880 16271 12288 61012478207 10000000000 5407218688419115562027144443)
    (Row.mk 16271 12288 54243 40960 61012478207 10000000000 18025263288594678842157828157)
    (Row.mk 54243 40960 40687 30720 61018942213 10000000000 13519848208620806922363472372)
    (Row.mk 40687 30720 162767 122880 61018942213 10000000000 54082995790291306013092506159)
    (Row.mk 162767 122880 27131 20480 61018942213 10000000000 9014433122201807950902172911) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
end
