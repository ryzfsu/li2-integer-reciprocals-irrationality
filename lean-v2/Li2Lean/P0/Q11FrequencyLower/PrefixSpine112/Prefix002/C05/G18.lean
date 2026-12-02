/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15541 20480 18653 24576 42957458303 10000000000 8157846519405391840931551420)
    (Row.mk 18653 24576 23321 30720 42957458303 10000000000 10198227032093050886209085505)
    (Row.mk 23321 30720 31101 40960 42957458303 10000000000 13598861209894052601784002772)
    (Row.mk 31101 40960 46661 61440 42979916391 10000000000 20400129550482469597770530360)
    (Row.mk 46661 61440 93341 122880 42979916391 10000000000 40803934542228661933762059090)
    (Row.mk 93341 122880 389 512 42979916391 10000000000 170031708139505988536676990) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
end
