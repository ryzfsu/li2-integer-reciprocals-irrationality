/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28727 20480 172381 122880 30901799813 5000000000 55904491985896329794583978695)
    (Row.mk 172381 122880 2155 1536 30901799813 5000000000 698851109039822174833873799)
    (Row.mk 2155 1536 57473 40960 30901799813 5000000000 18637228482936048585629308226)
    (Row.mk 57473 40960 86219 61440 61806120137 10000000000 27957641081382848271415162524)
    (Row.mk 86219 61440 172457 122880 61806120137 10000000000 55918878865060677195696741621)
    (Row.mk 172457 122880 14373 10240 61806120137 10000000000 4660206296307944831690623470) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
end
