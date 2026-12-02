/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4973 5120 119371 122880 51901550207 10000000000 45814191604614832577907912932)
    (Row.mk 119371 122880 11939 12288 51901550207 10000000000 4581783241341080434463325984)
    (Row.mk 11939 12288 39803 40960 51901550207 10000000000 15273824400336464911037768298)
    (Row.mk 39803 40960 29857 30720 51918288593 10000000000 11456278491853914028657131141)
    (Row.mk 29857 30720 119447 122880 51918288593 10000000000 45828754712634639225556296062)
    (Row.mk 119447 122880 19911 20480 51918288593 10000000000 7638732572778565528007267280) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
end
