/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16567 20480 99421 122880 9060948311 2000000000 41978577406483456264725614505)
    (Row.mk 99421 122880 1243 1536 9060948311 2000000000 524778045186862272151708883)
    (Row.mk 1243 1536 33153 40960 9060948311 2000000000 13995303265286745984094178416)
    (Row.mk 33153 40960 49739 61440 45325754177 10000000000 20994787974612221117385668279)
    (Row.mk 49739 61440 99497 122880 45325754177 10000000000 41993242075048809474565350529)
    (Row.mk 99497 122880 8293 10240 45325754177 10000000000 3499742347778379329429324824) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C03
end
