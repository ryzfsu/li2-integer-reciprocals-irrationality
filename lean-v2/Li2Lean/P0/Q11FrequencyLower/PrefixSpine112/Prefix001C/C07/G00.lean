/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 721 1024 86539 122880 40206806003 10000000000 39486144648167335854020799177)
    (Row.mk 86539 122880 43279 61440 40206806003 10000000000 19744915672664207531673117738)
    (Row.mk 43279 61440 28859 40960 40206806003 10000000000 13164506003127239733059509759)
    (Row.mk 28859 40960 21649 30720 20115491171 5000000000 9874301160084129772012581898)
    (Row.mk 21649 30720 17323 24576 20115491171 5000000000 7900178247640416402456059104)
    (Row.mk 17323 24576 14439 20480 20115491171 5000000000 6584096300497945285284084867) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
end
