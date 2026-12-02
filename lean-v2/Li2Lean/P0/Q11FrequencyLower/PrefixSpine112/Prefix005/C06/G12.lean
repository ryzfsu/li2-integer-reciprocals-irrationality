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

theorem g12 : chainSix packedCoefficients
    (Row.mk 11447 10240 137383 122880 28299746509 5000000000 49256827714369727825843636784)
    (Row.mk 137383 122880 68701 61440 28299746509 5000000000 24630225242539462783261881980)
    (Row.mk 68701 61440 45807 40960 28299746509 5000000000 16421357746243864284771763120)
    (Row.mk 45807 40960 859 768 14153112129 2500000000 307923099845821826831859348)
    (Row.mk 859 768 137459 122880 14153112129 2500000000 49271318694882385362440197043)
    (Row.mk 137459 122880 22913 20480 14153112129 2500000000 8212490232898005403005009237) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
end
