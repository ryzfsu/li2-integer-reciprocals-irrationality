/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22913 20480 137497 122880 5662539163 1000000000 49278564082852192692096701714)
    (Row.mk 137497 122880 34379 30720 5662539163 1000000000 12320546687819656073459664776)
    (Row.mk 34379 30720 9169 8192 5662539163 1000000000 3285720626844738947323271356)
    (Row.mk 9169 8192 68777 61440 14159580583 2500000000 24644716018516664152270614262)
    (Row.mk 68777 61440 137573 122880 14159580583 2500000000 49293054654369111320573911506)
    (Row.mk 137573 122880 5733 5120 14159580583 2500000000 2054028218945091119969855007) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
end
