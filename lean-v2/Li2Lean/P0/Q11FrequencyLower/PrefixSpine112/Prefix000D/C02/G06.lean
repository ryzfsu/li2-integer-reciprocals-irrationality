/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2447 4096 73429 122880 3419429817 1000000000 36933884852420401733317158250)
    (Row.mk 73429 122880 9181 15360 3419429817 1000000000 4617199602118458700894645476)
    (Row.mk 9181 15360 24489 40960 3419429817 1000000000 12313769580339739501679500698)
    (Row.mk 24489 40960 36743 61440 34222652671 10000000000 18472510312323621187628647559)
    (Row.mk 36743 61440 14701 24576 34222652671 10000000000 7389746493568786026648346409)
    (Row.mk 14701 24576 6127 10240 34222652671 10000000000 3079370355885122138684434907) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
end
