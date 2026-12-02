/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14183 10240 34043 24576 30843389947 5000000000 11098877376441588193873833420)
    (Row.mk 34043 24576 85117 61440 30843389947 5000000000 27748992482225964982950359951)
    (Row.mk 85117 61440 56751 40960 30843389947 5000000000 18500527678256096070133903030)
    (Row.mk 56751 40960 5321 3840 30845178017 5000000000 1734536909161229227958244595)
    (Row.mk 5321 3840 170291 122880 30845178017 5000000000 55508779139627390201371489228)
    (Row.mk 170291 122880 5677 4096 30845178017 5000000000 1850412572472492376810140436) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C06
end
