/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8407 10240 100903 122880 45846872273 10000000000 42264459466748848546450085696)
    (Row.mk 100903 122880 50461 61440 45846872273 10000000000 21134061773730547859078284786)
    (Row.mk 50461 61440 33647 40960 45846872273 10000000000 14090595867058129860923897781)
    (Row.mk 33647 40960 631 768 22933774917 5000000000 264221572674348438846228328)
    (Row.mk 631 768 100979 122880 22933774917 5000000000 42279115627632195205908858638)
    (Row.mk 100979 122880 16833 20480 22933774917 5000000000 7047129933398456610014120086) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
end
