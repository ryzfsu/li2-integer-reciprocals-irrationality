/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23597 20480 141601 122880 898818469 156250000 50060671057826921510142584973)
    (Row.mk 141601 122880 7081 6144 898818469 156250000 2503214506615269473734922417)
    (Row.mk 7081 6144 47213 40960 898818469 156250000 16689303063511930867821305861)
    (Row.mk 47213 40960 70829 61440 57536405753 10000000000 25035764116260827008976111116)
    (Row.mk 70829 61440 141677 122880 57536405753 10000000000 50075147258266495805369726521)
    (Row.mk 141677 122880 369 320 57536405753 10000000000 130413453822327705778648656) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
end
