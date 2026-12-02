/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6873 5120 164971 122880 61255980343 10000000000 54500851867271027716694061398)
    (Row.mk 164971 122880 16499 12288 61255980343 10000000000 5450445333241860387271515894)
    (Row.mk 16499 12288 55003 40960 61255980343 10000000000 18169351594991440201869228605)
    (Row.mk 55003 40960 41257 30720 12252332299 2000000000 13627914056235168413989645756)
    (Row.mk 41257 30720 165047 122880 12252332299 2000000000 54515257652320158096127579045)
    (Row.mk 165047 122880 27511 20480 12252332299 2000000000 9086476511185878055078943601) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
end
