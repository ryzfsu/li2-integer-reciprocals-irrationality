/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15579 20480 93493 122880 4304720759 1000000000 40833336992625052662378392052)
    (Row.mk 93493 122880 11689 15360 4304720759 1000000000 5104626520510236817918772115)
    (Row.mk 11689 15360 31177 40960 4304720759 1000000000 13613562435200218587076156099)
    (Row.mk 31177 40960 9355 12288 21534805163 5000000000 4084436241718941772627839470)
    (Row.mk 9355 12288 93569 122880 21534805163 5000000000 40848037498856258874613965094)
    (Row.mk 93569 122880 7799 10240 21534805163 5000000000 3404309379217437889132921164) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
end
