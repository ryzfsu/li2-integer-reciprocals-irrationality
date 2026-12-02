/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6551 4096 196549 122880 15072027281 2500000000 60470822350645148364513570749)
    (Row.mk 196549 122880 24571 15360 15072027281 2500000000 7559300735714039495448985783)
    (Row.mk 24571 15360 65529 40960 15072027281 2500000000 20159329803853585202110463048)
    (Row.mk 65529 40960 98303 61440 60288869847 10000000000 30240786464096052959133264580)
    (Row.mk 98303 61440 39325 24576 60288869847 10000000000 12097031287121601026477628623)
    (Row.mk 39325 24576 16387 10240 60288869847 10000000000 5040728327817507590771852304) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
end
