/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8217 10240 98623 122880 45009199483 10000000000 41824571673453323010404578362)
    (Row.mk 98623 122880 49321 61440 45009199483 10000000000 20914119522874886597820821389)
    (Row.mk 49321 61440 32887 40960 45009199483 10000000000 13943968796728827165705133689)
    (Row.mk 32887 40960 2467 3072 45030394357 10000000000 1045889342669269363643849929)
    (Row.mk 2467 3072 98699 122880 45030394357 10000000000 41839240995509976348059865736)
    (Row.mk 98699 122880 16453 20480 45030394357 10000000000 6973818042735234714551427441) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
end
