/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1215 1024 145819 122880 29189528803 5000000000 50863713248408913312628277370)
    (Row.mk 145819 122880 72919 61440 29189528803 5000000000 25433664400209612576082483257)
    (Row.mk 72919 61440 48619 40960 29189528803 5000000000 16956981445646302875540982636)
    (Row.mk 48619 40960 36469 30720 11678022607 2000000000 12718639964492816596169277028)
    (Row.mk 36469 30720 29179 24576 11678022607 2000000000 10175635072703920024416363740)
    (Row.mk 29179 24576 24319 20480 11678022607 2000000000 8480298475597868430336590747) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C01
end
