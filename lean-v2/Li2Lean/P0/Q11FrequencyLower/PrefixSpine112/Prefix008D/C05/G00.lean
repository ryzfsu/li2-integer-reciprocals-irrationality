/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1595 1024 191419 122880 30159085941 5000000000 59502925089595317231191290526)
    (Row.mk 191419 122880 95719 61440 30159085941 5000000000 29753255587498835545881867067)
    (Row.mk 95719 61440 63819 40960 30159085941 5000000000 19836699083574700940016803114)
    (Row.mk 63819 40960 47869 30720 60316519397 10000000000 14878420829194090380630015653)
    (Row.mk 47869 30720 38299 24576 60316519397 10000000000 11903453874631239175874215436)
    (Row.mk 38299 24576 31919 20480 60316519397 10000000000 9920142569977559024110454435) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
end
