/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6659 10240 79927 122880 37293386331 10000000000 38201095570419416618553032779)
    (Row.mk 79927 122880 39973 61440 37293386331 10000000000 19102397189149902249761602232)
    (Row.mk 39973 61440 5331 8192 37293386331 10000000000 2547232876641199978364118079)
    (Row.mk 5331 8192 4999 7680 2332467009 625000000 2388261992774038707652201649)
    (Row.mk 4999 7680 80003 122880 2332467009 625000000 38215890582610276401266095951)
    (Row.mk 80003 122880 13337 20480 2332467009 625000000 6369931540717596609945681855) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
end
